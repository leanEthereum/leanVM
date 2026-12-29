module

public import ProverAsm.Bus.X64.LayoutTables.LL.K3
public import ProverAsm.Heavy

/-!
# `layout_limb` meets its contract

The entry (`entry_step`) tests `a = even.or(missing)` and `b = odd.or(missing)` as the model computes them (`V`):
`a = b` goes to `kpath`, `b` set alone to `bpath`, `a` set and `a ≠ b` to `apath`. The keys `[min, max]` of the
products are tied to `flag` and the values (`MM`). `layoutLimb_spec` composes the three paths.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt HeadAt count restBlocks kvAt
  DyingNextPre DyingNextPost DyingNextSpec dyingNextLabel)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-! ## The values the entry computes, as the model has them -/

/-- `a = even.or(missing)` and `b = odd.or(missing)` set exactly when their tag words' low bits are (ghosts 28 and
27), with their values (ghosts 25 and 26), and `flag` (ghost 9). -/
def V (e o : Option Nat) (flag : Nat) (miss : Option Nat) (g : Nat → BitVec 64) : Prop :=
  ((g 28).toNat % 2 = 1 ↔ (e.or miss).isSome) ∧ (∀ x, e.or miss = some x → (g 25).toNat = x) ∧
    ((g 27).toNat % 2 = 1 ↔ (o.or miss).isSome) ∧ (∀ x, o.or miss = some x → (g 26).toNat = x) ∧ (g 9).toNat = flag

omit [Host] in
theorem V_pk {flag : Nat} : PK (V e o flag miss) := fun g g' hk h => by
  unfold V at h ⊢
  rw [hk 25 (by decide), hk 26 (by decide), hk 27 (by decide), hk 28 (by decide), hk 9 (by decide)]
  exact h

/-- **The facts at the entry**: no record, no block, `missing`'s address. -/
theorem held_e (h : LayoutLimbPre rt S σ0 e o miss m0) :
    Held rt σ0 m0 544 (fun g => MissG m0 g) (rL []) [] (g0 m0) m0 := by
  refine ⟨pre_df h, g0_miss, (fun _ hx => nomatch hx), σ0, ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [], []⟩,
    ⟨⟨(pre_rt h).2.1, (pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1⟩, fun _ ha => .inl ha, HoleKept.refl m0, ⟨rfl, rfl⟩⟩, ?_,
        ?_, ?_⟩
  · simp [GShape.blocks, Tables.tabsBlocks]
  · intro x hx
    simp [GShape.blocks, Tables.tabsBlocks] at hx
  · exact ⟨⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi => by simp at hi⟩, fun h => by simp at h,
      fun f hf => by simp at hf, rfl, fun i hi hi' => by simp at hi⟩

omit [Host] in
/-- `sete %al` keeps the low byte of what it sets. -/
theorem low8_merge (x v : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x v) = low .W8 v := by
  show (x.replaceLow (v.setWidth 8)).setWidth 8 = v.setWidth 8
  generalize v.setWidth 8 = b
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.replaceLow, show i < 64 by omega]
  rw [show (x.drop 8).append b = x.drop 8 ++ b from rfl, BitVec.getLsbD_append]
  simp [hi]

omit [Host] in
theorem and8_merge (c x v : BitVec 64) :
    BinOp.apply .and .W8 c (BinOp.apply .merge .W8 x v) = BinOp.apply .and .W8 c v := by
  show ext .W8 (low .W8 c &&& low .W8 (BinOp.apply .merge .W8 x v)) = ext .W8 (low .W8 c &&& low .W8 v)
  rw [low8_merge]

/-- The test of `b`'s tag word (`testq %rbp, %rbp`): `b` unset. -/
abbrev cB : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.var 23) (.var 2)) (.bin .or .W64 (.var 23) (.var 2))) (.lit 0)

/-- The test of `a`'s tag word (`testb $1, %r13b`): `a` unset. -/
abbrev cA : SBool := .cmp .eq .W8 (.bin .and .W8 (.bin .or .W32 (.var 4) (.var 23)) (.lit 1)) (.lit 0)

/-- The test `a == b` and `b` set (`cmpq; sete %al; testb %al, %bpl; jne`). -/
abbrev cE : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .or .W64 (.var 23) (.var 2))
    (.bin .merge .W8 (.var 24) (.ite (.cmp .eq .W64 aV bV) (.lit 1) (.lit 0)))) (.lit 0)).not

omit [Host] in
theorem optIs_tag {t v : BitVec 64} {x : Option Nat} (h : OptIs t v x) : t = if x.isSome then 1 else 0 := by
  cases x <;> simp [OptIs] at h ⊢ <;> first | exact h | exact h.1

omit [Host] in
theorem aV_eval [Kraken.Labels] {env : Env} (he : OptIs (env.vars 4) (env.vars 3) e)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) : ∀ x, e.or miss = some x → (aV.eval env).toNat = x := by
  intro x hx
  show (if (SBool.cmp .eq .W8 (.bin .and .W8 (.var 4) (.lit 1)) (.lit 0)).eval env then env.vars 24
    else env.vars 3).toNat = x
  rw [tag_test]
  cases e with
  | some y =>
    obtain ⟨h4, h3⟩ := he
    obtain rfl : y = x := Option.some.inj hx
    rw [h4]
    split
    · rename_i hc
      exact absurd hc (by decide)
    · exact h3
  | none =>
    rw [he]
    cases miss with
    | none => cases hx
    | some y =>
      obtain ⟨-, h24⟩ := hm
      obtain rfl : y = x := Option.some.inj hx
      split
      · exact h24
      · rename_i hc
        exact absurd hc (by decide)

omit [Host] in
theorem bV_eval [Kraken.Labels] {env : Env} (ho : OptIs (env.vars 2) (env.vars 8) o)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) : ∀ x, o.or miss = some x → (bV.eval env).toNat = x := by
  intro x hx
  show (if (SBool.cmp .eq .W8 (.bin .and .W8 (.var 2) (.lit 1)) (.lit 0)).eval env then env.vars 24
    else env.vars 8).toNat = x
  rw [tag_test]
  cases o with
  | some y =>
    obtain ⟨h2, h8⟩ := ho
    obtain rfl : y = x := Option.some.inj hx
    rw [h2]
    split
    · rename_i hc
      exact absurd hc (by decide)
    · exact h8
  | none =>
    rw [ho]
    cases miss with
    | none => cases hx
    | some y =>
      obtain ⟨-, h24⟩ := hm
      obtain rfl : y = x := Option.some.inj hx
      split
      · exact h24
      · rename_i hc
        exact absurd hc (by decide)

omit [Host] in
theorem or_isSome (x y : Option Nat) : (x.or y).isSome = (x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

omit [Host] in
theorem or_isNone (x y : Option Nat) : (x.or y).isNone = !(x.isSome || y.isSome) := by
  cases x <;> cases y <;> rfl

omit [Host] in
theorem cB_eval [Kraken.Labels] {env : Env} (ho : OptIs (env.vars 2) (env.vars 8) o)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) : cB.eval env = (o.or miss).isNone := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 (env.vars 23) (env.vars 2))
    (BinOp.apply .or .W64 (env.vars 23) (env.vars 2))) (BitVec.ofNat 64 0) = _
  rw [optIs_tag ho, optIs_tag hm, or_isNone]
  generalize o.isSome = a
  generalize miss.isSome = b
  cases a <;> cases b <;> decide

omit [Host] in
theorem cA_eval [Kraken.Labels] {env : Env} (he : OptIs (env.vars 4) (env.vars 3) e)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) : cA.eval env = (e.or miss).isNone := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W32 (env.vars 4) (env.vars 23))
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [optIs_tag he, optIs_tag hm, or_isNone]
  generalize e.isSome = a
  generalize miss.isSome = b
  cases a <;> cases b <;> decide

omit [Host] in
theorem cE_eval [Kraken.Labels] {env : Env} (ho : OptIs (env.vars 2) (env.vars 8) o)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) :
    cE.eval env = ((o.or miss).isSome && (aV.eval env == bV.eval env)) := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W64 (env.vars 23) (env.vars 2))
    (BinOp.apply .merge .W8 (env.vars 24) (if CmpOp.apply .eq .W64 (aV.eval env) (bV.eval env) then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = _
  rw [and8_merge, show CmpOp.apply .eq .W64 (aV.eval env) (bV.eval env) = (aV.eval env == bV.eval env) by
    simp [CmpOp.apply, low]]
  generalize (aV.eval env == bV.eval env) = q
  rw [optIs_tag ho, optIs_tag hm, or_isSome]
  generalize o.isSome = a
  generalize miss.isSome = b
  cases q <;> cases a <;> cases b <;> decide

omit [Host] in
/-- **`V` at ghosts the entry's edges give** (ghosts 25 to 28 by `σE`, 9 kept). -/
theorem V_of [Kraken.Labels] {env : Env} {g' : Nat → BitVec 64} {flag : Nat}
    (he : OptIs (env.vars 4) (env.vars 3) e) (ho : OptIs (env.vars 2) (env.vars 8) o)
    (hm : OptIs (env.vars 23) (env.vars 24) miss) (h25 : g' 25 = aV.eval env) (h26 : g' 26 = bV.eval env)
    (h27 : g' 27 = BinOp.apply .or .W64 (env.vars 23) (env.vars 2))
    (h28 : g' 28 = BinOp.apply .or .W32 (env.vars 4) (env.vars 23)) (h9 : (g' 9).toNat = flag) :
    V e o flag miss g' := by
  refine ⟨?_, fun x hx => h25 ▸ aV_eval he hm x hx, ?_, fun x hx => h26 ▸ bV_eval ho hm x hx, h9⟩
  · rw [h28, optIs_tag he, optIs_tag hm, or_isSome]
    generalize e.isSome = a
    generalize miss.isSome = b
    cases a <;> cases b <;> decide
  · rw [h27, optIs_tag ho, optIs_tag hm, or_isSome]
    generalize o.isSome = a
    generalize miss.isSome = b
    cases a <;> cases b <;> decide

/-- **The entry's tags and values**, as the precondition gives them (`missing`'s, ghosts 23 and 24). -/
theorem entry_opts (h : LayoutLimbPre rt S σ0 e o miss m0) :
    OptIs (g0 m0 4) (g0 m0 3) e ∧ OptIs (g0 m0 2) (g0 m0 8) o ∧ OptIs (g0 m0 23) (g0 m0 24) miss := by
  obtain ⟨tag, v, ht, hv, hm⟩ := miss_words h
  have h23 : g0 m0 23 = tag := by
    rw [show g0 m0 23 = word m0.dmem (off (rspOf m0) 8) by simp [g0, gE],
      ProverAsm.Bus.X64.LayoutTables.word_of_usizeAt ht]
    simp
  have h24 : g0 m0 24 = v := by
    rw [show g0 m0 24 = word m0.dmem (off (rspOf m0) 16) by simp [g0, gE],
      ProverAsm.Bus.X64.LayoutTables.word_of_usizeAt hv]
    simp
  refine ⟨?_, ?_, by rw [h23, h24]; exact hm⟩
  · rw [show g0 m0 4 = reg m0 .rsi from g0_reg .rsi, show g0 m0 3 = reg m0 .rdx from g0_reg .rdx]
    exact h.2.1
  · rw [show g0 m0 2 = reg m0 .rcx from g0_reg .rcx, show g0 m0 8 = reg m0 .r8 from g0_reg .r8]
    exact h.2.2.1

/-- **From the entry**: `a = b`, to `kP`; `a` unset and `b` set, to `bP false`; `a` set and not `b`, through
`malloc(8)` to `aM1`. The ghosts hold `V`. -/
theorem entry_step (hp : Placed code k) {Sm : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) :
    Eventually (step1 Host.exe) (fun st =>
      (e.or miss = o.or miss ∧ ∃ g, AtLL k S σ0 m0 kP
        (fun g d => Held rt σ0 m0 544 (PL m0 (V e o (reg m0 .r9).toNat miss)) (rL []) [] g d) g st) ∨
      (e.or miss = none ∧ (o.or miss).isSome ∧ ∃ g, AtLL k S σ0 m0 (bP false)
        (fun g d => Held rt σ0 m0 544 (PL m0 (V e o (reg m0 .r9).toNat miss)) (rL []) [] g d) g st) ∨
      ((e.or miss).isSome ∧ e.or miss ≠ o.or miss ∧ ∃ g, AtLL k S σ0 m0 aM1
        (fun g d => HMal rt σ0 m0 544 (PL m0 (V e o (reg m0 .r9).toNat miss)) (rL []) [] 50 8 g d) g st))
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 544 ≤ S := by omega
  have hC := ctx h hS
  have hA := entry_at (k := k) h hC (P := fun g d => Held rt σ0 m0 544 (fun g => MissG m0 g) (rL []) [] g d)
    (held_e h)
  obtain ⟨he, ho, hm⟩ := entry_opts h
  have h9 : (g0 m0 9).toNat = (reg m0 .r9).toNat := by rw [show g0 m0 9 = reg m0 .r9 from g0_reg .r9]
  have hV : ∀ g' : Nat → BitVec 64, g' 25 = aV.eval (entry.envAt k (g0 m0) m0) →
      g' 26 = bV.eval (entry.envAt k (g0 m0) m0) → g' 27 = BinOp.apply .or .W64 (g0 m0 23) (g0 m0 2) →
      g' 28 = BinOp.apply .or .W32 (g0 m0 4) (g0 m0 23) → g' 9 = g0 m0 9 → V e o (reg m0 .r9).toNat miss g' :=
    fun g' h25 h26 h27 h28 h9' => V_of (env := entry.envAt k (g0 m0) m0) he ho hm h25 h26 h27 h28
        (by rw [h9']; exact h9)
  have hcB := cB_eval (env := entry.envAt k (g0 m0) m0) ho hm
  have hcA := cA_eval (env := entry.envAt k (g0 m0) m0) he hm
  have hcE := cE_eval (env := entry.envAt k (g0 m0) m0) ho hm
  have haV := aV_eval (env := entry.envAt k (g0 m0) m0) he hm
  have hbV := bV_eval (env := entry.envAt k (g0 m0) m0) ho hm
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wE ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm', hc, hpc⟩ => .done _ (.inl ⟨?_, gOf σE (entry.envAt k (g0 m0) m0), ?_⟩),
      fun st' ⟨hm', hc, hpc⟩ => .done _ (.inr (.inl ⟨?_, ?_, gOf σE (entry.envAt k (g0 m0) m0), ?_⟩)),
      fun st' ⟨hm', hc, hpc⟩ => .done _ (.inl ⟨?_, gOf σE (entry.envAt k (g0 m0) m0), ?_⟩), fun st'
          ⟨hm', hc, hpc⟩ => ?_, trivial⟩
  · -- `a` and `b` unset
    have h1 : (o.or miss).isNone = true := hcB.symm.trans hc.1
    have h2 : (e.or miss).isNone = true := hcA.symm.trans hc.2.1
    rw [Option.isNone_iff_eq_none.mp h1, Option.isNone_iff_eq_none.mp h2]
  · exact l_edge h hS (A := entry) (B := kP) (by decide) (p := 7) (by decide) rfl hA g0_miss
      (Arith.blkIn_short (by decide) (by decide)) hm' hpc e_k0 (edgeOk2_within e_k0) (by decide +kernel)
      (by decide +kernel) (fun q hq => by simp [kP, mk] at hq) id rfl (fun q hq => nomatch hq) (fun q hq => nomatch hq)
      (fun h22 => ⟨h22, hV _ rfl rfl rfl rfl rfl⟩)
  · exact Option.isNone_iff_eq_none.mp (hcA.symm.trans hc.2.1)
  · have h1 : (o.or miss).isNone = false := hcB.symm.trans hc.1
    cases ho' : o.or miss <;> simp_all
  · exact l_edge h hS (A := entry) (B := bP false) (by decide) (p := 7) (by decide) rfl hA g0_miss
      (Arith.blkIn_short (by decide) (by decide)) hm' hpc e_b (edgeOk2_within e_b) (by decide +kernel)
      (by decide +kernel) (fun q hq => by simp [bP, mk] at hq) id rfl (fun q hq => nomatch hq) (fun q hq => nomatch hq)
      (fun h22 => ⟨h22, hV _ rfl rfl rfl rfl rfl⟩)
  · -- `a` and `b` set, their values equal
    have h1 : ((o.or miss).isSome && (aV.eval (entry.envAt k (g0 m0) m0) == bV.eval (entry.envAt k (g0 m0) m0)))
        = true := hcE.symm.trans hc.1
    have h2 : (e.or miss).isNone = false := hcA.symm.trans hc.2.1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨hb, hab⟩ := h1
    have ha : (e.or miss).isSome = true := Option.isSome_iff_ne_none.mpr fun hn => by rw [hn] at h2; cases h2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
    rw [hx, hy, ← haV x hx, ← hbV y hy, hab]
  · exact l_edge h hS (A := entry) (B := kP) (by decide) (p := 7) (by decide) rfl hA g0_miss
      (Arith.blkIn_short (by decide) (by decide)) hm' hpc e_k2 (edgeOk2_within e_k2) (by decide +kernel)
      (by decide +kernel) (fun q hq => by simp [kP, mk] at hq) id rfl (fun q hq => nomatch hq) (fun q hq => nomatch hq)
      (fun h22 => ⟨h22, hV _ rfl rfl rfl rfl rfl⟩)
  · -- `a` set, not `b` with `a`'s value: `malloc(8)`
    have h1 : ((o.or miss).isSome && (aV.eval (entry.envAt k (g0 m0) m0) == bV.eval (entry.envAt k (g0 m0) m0)))
        = false := hcE.symm.trans hc.1
    have h2 : (e.or miss).isNone = false := hcA.symm.trans hc.2.1
    have ha : (e.or miss).isSome = true := Option.isSome_iff_ne_none.mpr fun hn => by rw [hn] at h2; cases h2
    have hne : e.or miss ≠ o.or miss := fun hab => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
      have hy : o.or miss = some x := hab ▸ hx
      have hv : aV.eval (entry.envAt k (g0 m0) m0) = bV.eval (entry.envAt k (g0 m0) m0) :=
        BitVec.eq_of_toNat_eq ((haV x hx).trans (hbV x hy).symm)
      rw [hy, hv] at h1
      simp at h1
    obtain ⟨hr1, hr2⟩ := e_regs
    exact (l_mal (padF := fun _ => []) hmal hSm h (A := entry) (B := aM1) (by decide) (p := 7) (by decide) rfl
      hA g0_miss (fun L _ => Arith.blkIn_short (by decide) (by decide)) hm' hpc e_call (by decide +kernel)
      (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl (fun q hq => nomatch hq)
      (fun d2 q hq => by simp [aM1, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
      (Q := PL m0 (V e o (reg m0 .r9).toNat miss)) (fun d2 h22 => ⟨h22, hV _ rfl rfl rfl rfl rfl⟩)).mono
      fun _ hx => .inr (.inr ⟨ha, hne, hx⟩)

/-! ## `prod(flag, x, 0)`'s key: the ghosts `min` and `max` -/

omit [Host] in
theorem minS_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    ((minS x y).eval env).toNat = min (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [show CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) by simp [CmpOp.apply, low, BitVec.ult]]
  by_cases h1 : a.toNat < b.toNat <;> simp [h1] <;> omega

omit [Host] in
theorem maxB_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxB x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env) || CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = true
    then y.eval env else x.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [show CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) by simp [CmpOp.apply, low, BitVec.ult],
    show CmpOp.apply .eq .W64 a b = (a == b) by simp [CmpOp.apply, low]]
  by_cases h2 : a = b
  · subst h2
    simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

omit [Host] in
theorem maxS_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxS x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env)))
    = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [show CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) by simp [CmpOp.apply, low, BitVec.ult],
    show CmpOp.apply .eq .W64 a b = (a == b) by simp [CmpOp.apply, low]]
  by_cases h2 : a = b
  · subst h2
    simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

/-- Ghosts `i` and `j` the key `[min, max]` of the value ghost `v` and `flag` (ghost 9). -/
def MM (i j v : Nat) (g : Nat → BitVec 64) : Prop :=
  (g i).toNat = min (g v).toNat (g 9).toNat ∧ (g j).toNat = max (g v).toNat (g 9).toNat

omit [Host] in
theorem term_col (x : Nat) : FormRs.term [x] (eNew 1 0 0) = col x 0 := by
  show _ = FormRs.term [x] (gpowRs 0)
  rw [← Term.one_eq_gpow0]
  rfl

omit [Host] in
theorem term_prod (a b : Nat) : FormRs.term [min a b, max a b] (eNew 1 0 0) = prod b a 0 := by
  show _ = FormRs.term [min b a, max b a] (gpowRs 0)
  rw [← Term.one_eq_gpow0, Nat.min_comm, Nat.max_comm]
  rfl

omit [Host] in
theorem prodF_eq {g : Nat → BitVec 64} {i j v : Nat} (h : MM i j v g) :
    prodF g i j = prod (g 9).toNat (g v).toNat 0 := by
  rw [prodF, h.1, h.2, term_prod]

/-- **The key `[min(flag, a), max(flag, a)]` and `malloc(544)`**, `an3_step` with the key's ghosts. -/
theorem an3V (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aN3 (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(168, F)]) [(g 52, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 aM4
      (fun g d => HMal rt σ0 m0 544 (PL m0 (fun g => P g ∧ MM 55 56 25 g)) (rL [(168, F)]) [(g 52, 16)] 53 544 g d)
      g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wAN3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := an3_regs
  exact l_mal (padF := fun g => [(g 52, 16)]) hmal hSr h (A := aN3) (B := aM4) (by decide) (p := 8) (by decide) rfl
    hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc an3_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [an3_un])
    (fun q hq => by simp at hq; subst hq; simp) (fun d2 q hq => by simp [aM4, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => by
      have hk := keep_gC (k := k) (σs := [(55, minS (.var 25) (.var 9)), (56, maxB (.var 25) (.var 9))])
        (res := [(.rax, 53)]) (resM := []) (c := aN3) (d := st.data) (d2 := d2) (by simp) (by simp) (by simp) hP hP'
      exact ⟨hk.1, hk.2, minS_eval _ _ _, maxB_eval _ _ _⟩)

/-- **The key `[min(flag, b), max(flag, b)]` and `malloc(544)`**, `bn1t_step` with the key's ghosts. -/
theorem bn1tV (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F1 F2 : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN1 true) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (aFs F1 F2)) [(g 54, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM2 true)
      (fun g d => HMal rt σ0 m0 544 (PL m0 (fun g => P g ∧ MM 58 59 26 g)) (rL (aFs F1 F2)) [(g 54, 16)] 57 544 g d)
      g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN1t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bn1t_regs
  exact l_mal (padF := fun g => [(g 54, 16)]) hmal hSr h (A := bN1 true) (B := bM2 true) (by decide) (p := 8)
    (by decide) rfl hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc bn1t_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) (by simp [bn1t_un])
    (fun q hq => by simp at hq; rcases hq with rfl | rfl <;> simp) (fun d2 q hq => by simp [bM2, mk] at hq)
    (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => by
      have hk := keep_gC (k := k) (σs := [(58, minS (.var 26) (.var 9)), (59, maxS (.var 26) (.var 9))])
        (res := [(.rax, 57)]) (resM := []) (c := bN1 true) (d := st.data) (d2 := d2) (by simp) (by simp) (by simp)
        hP hP'
      exact ⟨hk.1, hk.2, minS_eval _ _ _, maxS_eval _ _ _⟩)

/-- **`bn1f_step` with the key's ghosts.** -/
theorem bn1fV (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bN1 false) (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([])) [(g 54, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (bM2 false)
      (fun g d => HMal rt σ0 m0 544 (PL m0 (fun g => P g ∧ MM 58 59 26 g)) (rL ([])) [(g 54, 16)] 57 544 g d)
      g' st') st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wBN1f ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := bn1f_regs
  exact l_mal (padF := fun g => [(g 54, 16)]) hmal hSr h (A := bN1 false) (B := bM2 false) (by decide) (p := 8)
    (by decide) rfl hA h22 (fun L hL => mk_blkIn7 rfl (by decide) (by decide) (by simpa using hL)) hm hpc bn1f_call
    (by decide +kernel) (by decide +kernel) hr1 hr2 (by decide) (by decide) rfl
    (fun q hq => nomatch hq) (fun d2 q hq => by simp [bM2, mk] at hq) (fun d2 => rfl) (fun d2 => rfl)
    (fun d2 hP' => by
      have hk := keep_gC (k := k) (σs := [(58, minS (.var 26) (.var 9)), (59, maxS (.var 26) (.var 9))])
        (res := [(.rax, 57)]) (resM := []) (c := bN1 false) (d := st.data) (d2 := d2) (by simp) (by simp) (by simp)
        hP hP'
      exact ⟨hk.1, hk.2, minS_eval _ _ _, maxS_eval _ _ _⟩)

/-! ## The sums' paths -/

omit [Host] in
theorem len_term {xs : List Nat} {c : E} : (FormRs.term xs c).terms.length ≤ 1 := by
  simp [FormRs.term]

/-- `V`'s facts and the key's (`MM`) at a cut, `V`'s alone kept. -/
theorem held_V {flag : Nat} {Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData}
    (hF : Held rt σ0 m0 544 (PL m0 (fun g => V e o flag miss g ∧ Q g)) r pad g d) :
    Held rt σ0 m0 544 (PL m0 (V e o flag miss)) r pad g d := by
  obtain ⟨hdf, ⟨h22, hV, -⟩, rest⟩ := hF
  exact ⟨hdf, ⟨h22, hV⟩, rest⟩

/-- **`b` set alone**, from `bP false` to the return: `sum [prod(flag, b, 0)]`. -/
theorem bpath (hp : Placed code k) {Sm Sa Si : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm + 544 ≤ S)
    (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S) (hid : IntoIterDropEmptySpec Si)
    (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0) {flag y : Nat}
    (hy : o.or miss = some y) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (bP false) (fun g d => Held rt σ0 m0 544 (PL m0 (V e o flag miss)) (rL []) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (({} : FormRs).add (prod flag y 0)) m0) st := by
  have hS : 544 ≤ S := by omega
  refine Eventually.bind (bpf_step hp hmal hSm h V_pk hA) fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (bm1f_step hp h hS hA1 (hmal_p hA1.p).1) fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (bn1fV hp hmal hSm h V_pk hA2) fun st3 ⟨g3, hA3⟩ => ?_
  refine Eventually.bind (bm2f_step hp h hS hA3 (hmal_p hA3.p).1) fun st4 hx => ?_
  rcases hx with hx | ⟨g4, hA4⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (bn2f_step hp h hS hA4) fun st5 ⟨g5, hA5⟩ => ?_
  obtain ⟨-, ⟨-, hV, hmm⟩, -⟩ := hA5.p
  have hF3 : prodF g5 58 59 = prod flag y 0 := by
    rw [prodF_eq hmm, hV.2.2.2.2, hV.2.2.2.1 y hy]
  have hA5' := hA5.withP (P' := fun g d => Held rt σ0 m0 544 (PL m0 (V e o flag miss))
      (rL ([] ++ [(128, prod flag y 0)]))
    [] g d) (by rw [← hF3]; exact held_V hA5.p)
  exact run001 hp hadd hSa hid hSi h72 h V_pk len_term hA5'

/-- **`a` set, `a ≠ b`**, from `aM1` to the return: `sum [col(a, 0), prod(flag, a, 0)]`, then `prod(flag, b, 0)`
when `b` is set. -/
theorem apath (hp : Placed code k) {Sm Sa Si : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm + 544 ≤ S)
    (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S) (hid : IntoIterDropEmptySpec Si)
    (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0) {flag x : Nat}
    (hx : e.or miss = some x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 aM1 (fun g d => HMal rt σ0 m0 544 (PL m0 (V e o flag miss)) (rL []) [] 50 8 g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (FormRs.sum
      ([some (col x 0), some (prod flag x 0), (o.or miss).map (prod flag · 0)].filterMap id)) m0) st := by
  have hS : 544 ≤ S := by omega
  refine Eventually.bind (am1_step hp h hS hA (hmal_p hA.p).1) fun st1 hx1 => ?_
  rcases hx1 with hx1 | ⟨g1, hA1⟩
  · exact .done _ (.inr hx1)
  refine Eventually.bind (an1_step hp hmal hSm h V_pk hA1) fun st2 ⟨g2, hA2⟩ => ?_
  refine Eventually.bind (am2_step hp h hS hA2 (hmal_p hA2.p).1) fun st3 hx3 => ?_
  rcases hx3 with hx3 | ⟨g3, hA3⟩
  · exact .done _ (.inr hx3)
  refine Eventually.bind (an2_step hp h hS hA3) fun st4 ⟨g4, hA4⟩ => ?_
  have hF1 : colF g4 = col x 0 := by
    rw [colF, hA4.p.2.1.2.2.1 x hx, term_col]
  have hA4' := hA4.withP (P' := fun g d => Held rt σ0 m0 544 (PL m0 (V e o flag miss)) (rL [(168, col x 0)]) [] g d)
    (by rw [← hF1]; exact hA4.p)
  refine Eventually.bind (ap1_step hp hmal hSm h V_pk hA4') fun st5 ⟨g5, hA5⟩ => ?_
  refine Eventually.bind (am3_step hp h hS hA5 (hmal_p hA5.p).1) fun st6 hx6 => ?_
  rcases hx6 with hx6 | ⟨g6, hA6⟩
  · exact .done _ (.inr hx6)
  refine Eventually.bind (an3V hp hmal hSm h V_pk hA6) fun st7 ⟨g7, hA7⟩ => ?_
  refine Eventually.bind (am4_step hp h hS hA7 (hmal_p hA7.p).1) fun st8 hx8 => ?_
  rcases hx8 with hx8 | ⟨g8, hA8⟩
  · exact .done _ (.inr hx8)
  refine Eventually.bind (an4_step hp h hS hA8) fun st9 ⟨g9, hA9⟩ => ?_
  obtain ⟨-, ⟨-, hV9, hmm9⟩, -⟩ := hA9.p
  have hF2 : prodF g9 55 56 = prod flag x 0 := by
    rw [prodF_eq hmm9, hV9.2.2.2.2, hV9.2.1 x hx]
  have hA9' := hA9.withP (P' := fun g d => Held rt σ0 m0 544 (PL m0 (V e o flag miss))
    (rL (aFs (col x 0) (prod flag x 0))) [] g d) (by rw [← hF2]; exact held_V hA9.p)
  refine Eventually.bind (ap2_step hp h hS hA9') fun st10 hx10 => ?_
  rcases hx10 with ⟨hb, g10, hA10⟩ | ⟨hb, g10, hA10⟩
  · -- `b` set: its form too
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hV9.2.2.1).mp hb)
    rw [hy]
    refine Eventually.bind (bpt_step hp hmal hSm h V_pk hA10) fun st11 ⟨g11, hA11⟩ => ?_
    refine Eventually.bind (bm1t_step hp h hS hA11 (hmal_p hA11.p).1) fun st12 hx12 => ?_
    rcases hx12 with hx12 | ⟨g12, hA12⟩
    · exact .done _ (.inr hx12)
    refine Eventually.bind (bn1tV hp hmal hSm h V_pk hA12) fun st13 ⟨g13, hA13⟩ => ?_
    refine Eventually.bind (bm2t_step hp h hS hA13 (hmal_p hA13.p).1) fun st14 hx14 => ?_
    rcases hx14 with hx14 | ⟨g14, hA14⟩
    · exact .done _ (.inr hx14)
    refine Eventually.bind (bn2t_step hp h hS hA14) fun st15 ⟨g15, hA15⟩ => ?_
    obtain ⟨-, ⟨-, hV15, hmm15⟩, -⟩ := hA15.p
    have hF3 : prodF g15 58 59 = prod flag y 0 := by
      rw [prodF_eq hmm15, hV15.2.2.2.2, hV15.2.2.2.1 y hy]
    have hA15' := hA15.withP (P' := fun g d => Held rt σ0 m0 544 (PL m0 (V e o flag miss))
      (rL ([(64, col x 0), (96, prod flag x 0)] ++ [(128, prod flag y 0)])) [] g d) (by rw [← hF3]; exact held_V hA15.p)
    exact run111 hp hadd hSa hid hSi h72 h V_pk len_term len_term len_term hA15'
  · -- `b` unset
    have hn : o.or miss = none := by
      cases hq : o.or miss with
      | none => rfl
      | some y => exact absurd ((hV9.2.2.1).mpr (by rw [hq]; rfl)) hb
    rw [hn]
    exact run110 hp hadd hSa hid hSi h72 h V_pk len_term len_term hA10

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`layout_limb` meets its contract**, given its code placed and the contracts of `malloc`, `dying_next`, `<Form as
Add>::add` and the drop glue of an emptied `array::IntoIter<Option<Form>, 3>`, for stacks within `layout_limb`'s. -/
theorem layoutLimb_spec (hp : Placed code k) {Sm Sd Sa Si : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm ≤ Sr)
    (hdn : DyingNextSpec rt Sd) (hSd : Sd ≤ Sr) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa ≤ Sr)
    (hid : IntoIterDropEmptySpec Si) (hSi : Si ≤ Sr) (h72 : 72 ≤ Si) : LayoutLimbSpec rt Sr := by
  intro S σ0 e o miss hst m0 h
  have hl : Kraken.label! layoutLimbLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  unfold layoutLimbStack at hst
  refine Eventually.mono (p := Done rt S σ0 (layoutLimbRs e o (reg m0 .r9).toNat miss) m0)
    (Eventually.bind (entry_step hp hmal (by omega) h) fun st hx => ?_) fun st hd => ?_
  rotate_left
  · rcases hd with ⟨h1, h2, h3⟩ | hs
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inr hs
  rcases hx with ⟨hab, g, hA⟩ | ⟨ha, hb, g, hA⟩ | ⟨ha, hab, g, hA⟩
  · refine kpath hp hmal (by omega) hdn (by omega) h V_pk (fun g hV hna => ?_) (fun g g' hV hV' hsa => ?_) hA
    · have hn : e.or miss = none := by
        cases hq : e.or miss with
        | none => rfl
        | some x => exact absurd ((hV.1).mpr (by rw [hq]; rfl)) hna
      rw [layoutLimbRs]
      simp [← hab, hn]
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((hV.1).mp hsa)
      rw [layoutLimbRs, hV'.2.1 x hx, term_col]
      simp [← hab, hx]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
    have he := bpath hp hmal (by omega) hadd (by omega) hid (by omega) h72 h hy hA
    have hF : layoutLimbRs e o (reg m0 .r9).toNat miss = ({} : FormRs).add (prod (reg m0 .r9).toNat y 0) := by
      rw [layoutLimbRs]
      simp [ha, hy, FormRs.sum]
    rwa [hF]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
    have he := apath hp hmal (by omega) hadd (by omega) hid (by omega) h72 h hx hA
    have hF : layoutLimbRs e o (reg m0 .r9).toNat miss =
        FormRs.sum ([some (col x 0), some (prod (reg m0 .r9).toNat x 0),
          (o.or miss).map (prod (reg m0 .r9).toNat · 0)].filterMap id) := by
      rw [layoutLimbRs, ite_eq_right hab, hx]
      rfl
    rwa [hF]

end

#guard_axioms layoutLimb_spec

end

end ProverAsm.Bus.X64.LayoutTables.LL
