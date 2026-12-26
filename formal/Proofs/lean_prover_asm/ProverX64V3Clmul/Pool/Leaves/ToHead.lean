module

public import ProverX64V3Clmul.Pool.Leaves.Step

/-!
# `build_leaves`' trampoline: from the entry to the task loop's head

`to_head`: from the entry, the claim not empty, the walks of the entry, `k21` (the captures) and
`k24` (the tasks' `Vec`) reach the task loop's head at the claim's first task (`Ph`), the runtime as
at the entry, the output untouched.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

public section

/-- `t + 2 t` words of 8 bytes: `24 t`. -/
theorem m24_eval (t : Nat) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 t)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (24 * t) := by
  change (BitVec.ofNat 64 t + BitVec.ofNat 64 t * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega


/-! ## Aliases -/

theorem ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

/-- A ghost that is its region's base. -/
theorem al_self [Host] {c : Cut2} {k r j n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j, n)) :
    (Sym.var j).eval (c.envAt k g d) = (c.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [base_of h, ofInt_zero, BitVec.add_zero]; rfl

/-- A ghost `8` below its region's base. -/
theorem al_m8 [Host] {c : Cut2} {k r j j' n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j', n)) {a : BitVec 64} (h1 : g j = a) (h2 : g j' = off a 8) :
    (Sym.var j).eval (c.envAt k g d) = (c.envAt k g d).base r + BitVec.ofInt 64 (-8) := by
  rw [base_of h, h2, off, BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide,
    BitVec.add_zero]
  exact h1

/-- An object's entry `24 i` bytes into a buffer whose address is the word at region `r`. -/
theorem eval_entry [Host] {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {r : Nat}
    {buf : BitVec 64} {i : Nat} (hb : UsizeAt d.dmem ((c.envAt k g d).base r + BitVec.ofNat 64 0) buf.toNat)
    {e : Sym} (he : e.eval (c.envAt k g d) = BitVec.ofNat 64 i) :
    (Sym.bin .add .W64 (.load r 0 8) (.bin .mul .W64 (.bin .add .W64 e (.bin .mul .W64 e (.lit 2))) (.lit 8))).eval
      (c.envAt k g d) = off buf (24 * i) := by
  have hl : (Sym.load r 0 8).eval (c.envAt k g d) = buf := by
    rw [load_usize hb, ofNat_toNat']
  show BinOp.apply .add .W64 ((Sym.load r 0 8).eval _) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
    (e.eval _) (BinOp.apply .mul .W64 (e.eval _) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [hl, he, m24_eval]; rfl

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.rt0 (hx : Ok x) : Rt x x.m0 :=
  ⟨x.σ0, hx.rtAt, hx.tls, by simp, fun _ h ↦ .inl h, fun _ hb ↦ (by cases hb), fun _ _ hu ↦ hu, rfl, rfl⟩

theorem Ok.start_lt (hx : Ok x) : x.start < x.y.tasks.length := by
  have := hx.claim; have := hx.stopLe; omega

theorem Ok.len_lt (hx : Ok x) : x.y.tasks.length < 2 ^ 64 := (R.tlen hx.reads0).1

/-- **Stack writes keep the output's bytes before a task.** -/
theorem Ok.memT (hx : Ok x) {t : Nat} {d d' : MachineData}
    (hs : SameOutside d.dmem d'.dmem (scratchRet x.m0 x.S)) (h : MemT x t d) : MemT x t d' :=
  fun p hp ↦ (hs p fun h ↦ hx.apart p h (.inr hp)).trans (h p hp)

end

theorem entry_dirty : entry.dirty = [] := rfl

/-- The frame cuts' ranges: only the frame writable. -/
theorem ro_k21 : ∀ r < k21.rs.length, r ∉ k21.ro → r = 0 := by decide
theorem ro_k24 : ∀ r < k24.rs.length, r ∉ k24.ro → r = 0 := by decide
theorem ro_head : ∀ r < head.rs.length, r ∉ head.ro → r = 0 := by decide

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The entry's walk**: the claim not empty, the captures' cut `k21`. -/
theorem to_k21 (hp : Placed code k) (hx : Ok x) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH k21 (P21 x) g' st' (rtRel x.σ0.own))
      ⟨x.m0, Host.addrOf (k + entry.i)⟩ := by
  have hA := entry_at (k := k) hx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the empty claim's `ret`: not this claim
    exfalso
    have h := hc.1
    simp only [SBool.eval, Sym.eval, ult_eval] at h
    change (!decide ((g0 x 4).toNat < (g0 x 3).toNat)) = true at h
    have h4 : g0 x 4 = reg x.m0 .rsi := hA.fixed.regs .rsi
    have h3 : g0 x 3 = reg x.m0 .rdx := hA.fixed.regs .rdx
    rw [h4, h3, hx.rsi, hx.rdx] at h
    have := hx.claim
    simp at h
    omega
  · let env := entry.envAt k (g0 x) x.m0
    obtain ⟨hs, hk, hin, hr⟩ := hx.leaf hA (.inr rfl) rfl hm (writes_edge e_entry_k21)
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have e20 : gOf [(20, .load 1 0 8)] env 20 = x.y.c := by
      rw [gOf_some rfl]
      show env.load 1 0 8 = _
      have : (Sym.load 1 0 8).eval env = _ := load_usize (env := env) (r := 1) (o := 0)
        (by rw [base_of rfl, g0_5 hx, BitVec.add_zero]; exact R.data hx.reads0)
      rw [← ofNat_toNat' x.y.c]; exact this
    have e17 : gOf [(20, .load 1 0 8)] env 17 = x.fb := by rw [gOf_var rfl]; exact g0_17
    refine .done _ ⟨_, frameEdge (B := k21) (σ := [(20, .load 1 0 8)]) (p := 4) hA rfl
      (fun q hq ↦ by rw [entry_dirty] at hq; cases hq) hm hpc
      e_entry_k21 rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_⟩
    · refine fresh_in hx hk0 ro_k21 rfl rfl e17 (by decide) fun r hr b n hb ↦ ?_
      have hr4 : r = 4 := by have := regions_lt (B := k21.toCut) hb; have : k21.rs.length = 5 := rfl; omega
      subst hr4
      rw [Cut.regions_get] at hb
      simp only [k21, rs4, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e20]
      exact ⟨by decide, R.nwC hx.reads0, hx.rgC⟩
    · intro q hq
      simp only [k21, List.mem_singleton] at hq
      subst hq
      show gOf _ env 20 = (k21.envAt k _ st'.data).base 4 + BitVec.ofInt 64 0
      rw [base_of rfl]; exact (BitVec.add_zero _).symm
    · obtain ⟨hrt, hout⟩ := hx.stackKeep hs hk hx.rt0
      refine ⟨e20, hrt, fun p hp ↦ ?_, hm.df.trans hx.df⟩
      rw [hout p hp]
      simp only [bef, before_self]

/-- **The captures' walk**: the tasks' `Vec`, the cut before the task loop. -/
theorem k21_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH k21 (P21 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH k24 (P24 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨f20, hrt, hmem, hdf⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK21 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := k21.envAt k g st.data
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  obtain ⟨hs, hk, hin, hr'⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_edge e_k21_k24)
  have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have htv : (Sym.load 4 0 8).eval env = x.y.tv := by
    rw [load_usize (env := env) (by rw [base_of rfl, f20, BitVec.add_zero]; exact R.tv hr), ofNat_toNat']
  have e21 : gOf σK env 21 = x.y.tv := by rw [gOf_some rfl]; exact htv
  have e81 : gOf σK env 81 = off x.y.tv 8 := by
    rw [gOf_some rfl]; show BinOp.apply .add .W64 _ _ = _; rw [htv]; rfl
  have e20 : gOf σK env 20 = x.y.c := by rw [gOf_var rfl]; exact f20
  have e17 : gOf σK env 17 = x.fb := by
    rw [gOf_var rfl]
    have := hA.fixed.base
    show g 17 = _
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  have nwTv := R.nwTv hr
  unfold NoWrap at nwTv
  refine .done _ ⟨_, frameEdge (B := k24) (σ := σK) (p := 5) hA rfl (fun q hq ↦ by
      simp only [k21, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    e_k21_k24 rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_⟩
  · refine fresh_in hx hk0 ro_k24 rfl rfl e17 (by decide) fun r hr5 b n hb ↦ ?_
    have hr5' : r = 5 := by have := regions_lt (B := k24.toCut) hb; have : k24.rs.length = 6 := rfl; omega
    subst hr5'
    rw [Cut.regions_get] at hb
    simp only [show k24.rs[5]? = some (81, 16) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [e81]
    refine ⟨by decide, ?_, hx.rgTv⟩
    unfold NoWrap; rw [toNat_off (by omega)]; omega
  · intro q hq
    simp only [k24, claimAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact al_self rfl
    · exact al_m8 (j := 21) rfl e21 e81
  · exact ⟨⟨e20, e21, e81⟩, (hx.stackKeep hs hk hrt).1, hx.memT hs hmem, hm.df.trans hdf⟩

/-- **The walk before the task loop**: the claim's first task, the loop's head. -/
theorem k24_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH k24 (P24 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH head (Ph x) g' st' (rtRel x.σ0.own) ∧
      (g' 22).toNat = x.start) st := by
  obtain ⟨⟨f20, f21, f81⟩, hrt, hmem, hdf⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK24 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := k24.envAt k g st.data
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  obtain ⟨hs, hk, hin, hr'⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_edge e_k24_head)
  have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hst := hx.start_lt
  have hlen := hx.len_lt
  have g4 : g 4 = BitVec.ofNat 64 x.start := by
    have h4 : g 4 = reg x.m0 .rsi := hA.fixed.regs .rsi
    rw [h4, ← hx.rsi, ofNat_toNat']
  have e22 : gOf σH0 env 22 = BitVec.ofNat 64 x.start := by rw [gOf_some rfl]; exact g4
  have e23 : gOf σH0 env 23 = off x.y.tp (24 * x.start) := by
    rw [gOf_some rfl]
    exact eval_entry (by rw [base_of rfl, f81, BitVec.add_zero]; exact R.tp hr) g4
  have e17 : gOf σH0 env 17 = x.fb := by
    rw [gOf_var rfl]
    have := hA.fixed.base
    show g 17 = _
    simp only [Ctx.fb, Ctx.rsp0]
    rw [← this, BitVec.add_sub_cancel]
  have nwTp := R.nwTp hr
  unfold NoWrap at nwTp
  have e81 : gOf σH0 env 81 = off x.y.tv 8 := (gOf_var rfl).trans f81
  have t22 : (gOf σH0 env 22).toNat = x.start := by
    rw [e22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine .done _ ⟨_, frameEdge (B := head) (σ := σH0) (p := 6) hA rfl (fun q hq ↦ by
      simp only [k24, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
    e_k24_head rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, t22⟩
  · refine fresh_in hx hk0 ro_head rfl rfl e17 (by decide) fun r hr6 b n hb ↦ ?_
    have hr6' : r = 6 := by have := regions_lt (B := head.toCut) hb; have : head.rs.length = 7 := rfl; omega
    subst hr6'
    rw [Cut.regions_get] at hb
    simp only [show head.rs[6]? = some (23, 24) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [e23]
    refine ⟨by decide, ?_, hx.rgTask hst⟩
    unfold NoWrap; rw [toNat_off (by omega)]; omega
  · intro q hq
    simp only [head, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact al_self rfl
    · exact al_m8 (j := 21) (a := x.y.tv) rfl ((gOf_var rfl).trans f21) e81
    · rw [base_of rfl, ofInt_zero, BitVec.add_zero, e23]
      exact eval_entry (by rw [base_of rfl, e81, BitVec.add_zero]; exact R.tp hr') e22
  · refine ⟨⟨(gOf_var rfl).trans f20, (gOf_var rfl).trans f21, e81⟩,
      ⟨le_of_eq t22.symm, by rw [t22]; exact hx.claim, by rw [t22, e22], by rw [t22, e23]⟩,
      (hx.stackKeep hs hk hrt).1, by rw [t22]; exact hx.memT hs hmem, hm.df.trans hdf⟩

/-- **From the entry to the task loop's head**, at the claim's first task. -/
theorem to_head (hp : Placed code k) (hx : Ok x) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH head (Ph x) g' st' (rtRel x.σ0.own) ∧
      (g' 22).toNat = x.start) ⟨x.m0, Host.addrOf (k + entry.i)⟩ :=
  (to_k21 hp hx).bind fun _ ⟨_, h1⟩ ↦ (k21_step hp hx h1).bind fun _ ⟨_, h2⟩ ↦ k24_step hp hx h2

end

end

end ProverX64V3Clmul.Pool.Leaves
