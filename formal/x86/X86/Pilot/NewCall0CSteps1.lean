module

public import X86.Pilot.NewCall0CKit
public import X86.Pilot.NewCall0CSteps
import all X86.Pilot.NewCall0W0
import all X86.Pilot.NewCall0W9
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's walk-only steps

`s87`: the transcript's proof pointer stored, its offsets and checked byte and the announced scalars' buffer cleared,
to the announced loop (97) with the transcript `TM` at `Transcript::new`'s sponge. `s2052`,
`s2086`, `s2114`, `s2234`: to the stream's copy (2058), the taus' maximum (2089), the table logs' loop (2122) and the
block members' loop (2241).
-/

namespace X86.Pilot.NewCall0CSteps1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0W0 X86.Pilot.NewCall0W9 X86.Pilot.NewCall0CModel X86.Pilot.SpongeModel

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
private theorem w87_chk : findWrite 0 1584 w87.S0.mem = some (.lit 0, 0) := by decide +kernel

/-- **To the announced scalars' loop** (87 to 97): the transcript's proof pointer stored, its offsets and checked
byte cleared, the announced buffer cleared. -/
theorem s87 {k : Nat} (hp : Placed code k) : S87 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S87 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r12.trans (eval_ptr rfl 1232).symm, hX.r13.trans (eval_ptr rfl 1247).symm,
        hX.r15.trans (eval_ptr rfl 592).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w87_ok with kp bx sp r12 r13 r15 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20
    ww rg
  walk_open hp w87 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hr : w87.S0.regions[0]? = some 3392 := by rw [rg]; rfl
  have wd : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w87.S0.mem 0 o 8).eval E :=
    fun o ho => Sym.Match.word hm1 hwf hr rfl ho
  have keepT : ∀ o, o + 8 ≤ 328 → word st1.data.dmem (T m + BitVec.ofNat 64 o) =
      word st.data.dmem (T m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf1 (by rw [t_off hpre (by omega)]; omega) fun q ⟨p, hp, h1, h2⟩ => by
      rw [t_off hpre (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hn : (word st.data.dmem (T m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [← len_pending, hX.sp]; simp [s0]
  have hs : SpongeModel.spongeOf st1.data.dmem (T m) = s0 m i :=
    (spongeOf_congr hn fun j hj => hf1 _ fun ⟨p, hp, h1, h2⟩ => by
      rw [t_off hpre (by omega)] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega).trans hX.sp
  have tw : ∀ o, T m + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (1232 + o) := fun o => by
    unfold T; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hchk : st1.data.dmem.get? (T m + BitVec.ofNat 64 352) = some 0 := by
    have := Match.bytesAt_write hm1 (r := 0) (o := 1584) (n := 1) (b := R m) (sz := 3392) rfl (by decide)
      (v := .lit 0) fun j hj => by
        obtain rfl : j = 0 := by omega
        exact w87_chk
    have h0 := this 0 (by simp)
    rw [BitVec.add_zero] at h0
    rw [tw, h0]
    simp [byteOf, Sym.eval]
  have hT : TM m i (s0 m i, 0, 0) st1.data.dmem :=
    ⟨hs, by simp [s0], by rw [← BitVec.add_zero (T m), keepT 0 (by decide), BitVec.add_zero]; exact hX.gnd,
      by rw [tw, wd _ (by decide), l20]; exact hX.rbx, by rw [tw, wd _ (by decide), l19]; rfl,
      Nat.two_pow_pos 64, by rw [tw, wd _ (by decide), l18]; rfl, Nat.two_pow_pos 64, hchk⟩
  exact .done _ ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww rfl (by decide) hsp, by decide,
    (reg_of hm1 r12).trans (eval_ptr rfl 1232), (reg_of hm1 r13).trans (eval_ptr rfl 1247),
    (reg_of hm1 r15).trans (eval_ptr rfl 592), (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp, by decide,
    (reg_of hm1 bx).trans rfl, (reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14, Nat.zero_le _, hT,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **To the stream's copy** (2052 to 2058). -/
theorem s2052 {k : Nat} (hp : Placed code k) : S2052 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2052 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2052_ok with cs kp ax cx dx si sp mem rg
  walk_open hp w2052 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide,
    (reg_cs hm1 cs (q := .rbp) rfl).trans hX.rbp⟩

/-- **To the taus' maximum** (2086 to 2089). -/
theorem s2086 {k : Nat} (hp : Placed code k) : S2086 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2086 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2086_ok with cs kp ax cx dx sp mem rg
  walk_open hp w2086 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide,
    (reg_cs hm1 cs (q := .rbp) rfl).trans hX.rbp⟩

/-- **To the table logs' loop** (2114 to 2122). -/
theorem s2114 {k : Nat} (hp : Placed code k) : S2114 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2114 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2114_ok with kp ax bx cx sp r12 r14 mem rg
  walk_open hp w2114 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_dmem hX.cb (hm1.dmem_eq hwf mem) hm1.df hsp, by decide,
    (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp⟩

/-- **To the block members' loop** (2234 to 2241). -/
theorem s2234 {k : Nat} (hp : Placed code k) : S2234 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.cb.cf.kept 0
  have hm : Match E S2234 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w2234_ok with kp ax bx sp l1 l2 l3 l4 ww rg
  walk_open hp w2234 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  exact .done _ ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww rfl (by decide) hsp, by decide,
    (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp⟩

end

end X86.Pilot.NewCall0CSteps1
