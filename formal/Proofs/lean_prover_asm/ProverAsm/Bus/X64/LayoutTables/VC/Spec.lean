module

public import ProverAsm.Bus.X64.LayoutTables.VC.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Bus.X64.LayoutTables.Leaf
import ProverAsm.Heavy

/-!
# `value_column` meets its contract

The arguments' three cases (`ValueColumnArgs`):

- an empty range (`to ≤ from`): the entry walk's first `ret` (`exit_none`);
- a whole aligned lane: its last `ret`, `18 + from / 8` (`exit_lane`);
- one of `VALUE_WORDS`' eight triples: the jump through the table at directive 22 (`c22_step`). The table's entry
  is the loaded bytes (`VcJtAt`), whose entries give the arm (`jt_target`).
  The arm compares `to` and `at` and returns the column (`arm_step`).

A leaf whose conditions the case contradicts: in the first two cases by the conditions' values (`c1_eval`,
`c2_eval`, `c3_eval`), in the third by a finite check of the conditions on the triple (`ta_of`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.VC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutValueColumn

set_option Elab.async false

@[expose] public section

/-! ## The conditions -/

/-- No labels. -/
@[instance_reducible] def noLabelsV : Kraken.Labels := ⟨fun _ => none⟩

/-- An environment with `from`, `to` and `at` as ghosts 5, 4 and 3. -/
def envTA (f t a : BitVec 64) : Env :=
  { regs := fun _ => 0, flags := ⟨false, false, false, false, false, false⟩, mem0 := ∅, regions := [],
    vars := fun i => if i = 3 then a else if i = 4 then t else f }

/-- The conditions `cs` hold in `envTA` at `(f, t, a)`. -/
def condsTA (cs : List (SBool × Bool)) (x : Nat × Nat × Nat) : Bool :=
  cs.all fun p => @SBool.eval noLabelsV (envTA (BitVec.ofNat 64 x.1) (BitVec.ofNat 64 x.2.1)
    (BitVec.ofNat 64 x.2.2)) p.1 == p.2

theorem allOf_all {α : Type} {P : α → Prop} {p : α → Bool} (hp : ∀ a, P a → p a = true) :
    ∀ {l : List α}, AllOf P l → l.all p = true
  | [], _ => rfl
  | a :: _, ⟨ha, hl⟩ => by simp only [List.all_cons, hp a ha, allOf_all hp hl, Bool.and_self]

/-- **What a leaf's conditions say of the triple** `(f, t, a)` of a finite list `L`, by a finite check. `he` (by
`rfl`) says the conditions read nothing but ghosts 3, 4 and 5. -/
theorem ta_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    (he : CondsOk env cs = @CondsOk noLabelsV (envTA (env.vars 5) (env.vars 4) (env.vars 3)) cs)
    {L : List (Nat × Nat × Nat)} {Q : Nat × Nat × Nat → Prop} (hQ : ∀ x ∈ L, condsTA cs x = true → Q x)
    {x : Nat × Nat × Nat} (hx : x ∈ L) (h5 : env.vars 5 = BitVec.ofNat 64 x.1)
    (h4 : env.vars 4 = BitVec.ofNat 64 x.2.1) (h3 : env.vars 3 = BitVec.ofNat 64 x.2.2) : Q x := by
  have h' : @CondsOk noLabelsV (envTA (env.vars 5) (env.vars 4) (env.vars 3)) cs := he ▸ h
  rw [h5, h4, h3] at h'
  exact hQ x hx (allOf_all (fun p hp => by simp [hp]) h')

theorem c1_eval [Kraken.Labels] (env : Env) :
    (SBool.not (.cmp .ult .W64 (.var 5) (.var 4))).eval env = !decide ((env.vars 5).toNat < (env.vars 4).toNat) := by
  show (!(CmpOp.apply .ult .W64 (env.vars 5) (env.vars 4))) = _
  simp [CmpOp.apply, low, BitVec.ult]

theorem c2_eval [Kraken.Labels] (env : Env) (h : (env.vars 5).toNat % 8 = 0) :
    (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 5) (.lit 7)) (.lit 0))).eval env = false := by
  show (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 5) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0))) = _
  simp only [CmpOp.apply, BinOp.apply, Bool.not_eq_false', beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp [low, ext, BitVec.toNat_and, BitVec.toNat_setWidth]
  have : (env.vars 5).toNat % 256 &&& 7 = (env.vars 5).toNat % 256 % 8 :=
    Nat.and_two_pow_sub_one_eq_mod _ 3
  omega

theorem c3_eval [Kraken.Labels] (env : Env) (h4 : env.vars 4 = env.vars 5 + BitVec.ofNat 64 8)
    (h3 : env.vars 3 = 0) :
    (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 (.bin .add .W64 (.var 5) (.lit 8)) (.var 4))
      (.var 3)) (.lit 0))).eval env = false := by
  show (!(CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64
    (BinOp.apply .add .W64 (env.vars 5) (BitVec.ofNat 64 8)) (env.vars 4)) (env.vars 3)) (BitVec.ofNat 64 0))) = _
  rw [h4, h3]
  simp [CmpOp.apply, BinOp.apply, low, ext]

/-- `VALUE_WORDS`. -/
theorem valueWords_eq : valueWordsRs = [(42, 48, 2), (80, 82, 0), (42, 50, 0), (50, 58, 0), (58, 62, 0),
    (62, 70, 0), (70, 78, 0), (78, 82, 0)] := by
  decide +kernel

/-! ## The entry -/

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- No heap memory. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 0 labs

/-- The jump table's address. -/
abbrev jtA : BitVec 64 := (Kraken.label! valueColumnJtLabel).toBitVec

/-- At every cut: the direction flag and memory unchanged. -/
def PM (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun _ d =>
  d.df = m0.df ∧ ∀ a, d.dmem.get? a = m0.dmem.get? a

theorem g0_18 : g0 m0 18 = jtA := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by decide⟩]
  rfl

theorem g0_17 : g0 m0 17 = rspOf m0 := by
  rw [g0, entryG_low (by decide)]
  show rspOf m0 - BitVec.ofNat 64 0 = _
  simp

theorem g0_reg (r : Reg64) (hr : r.idx < 16) : g0 m0 r.idx = reg m0 r := by
  rw [g0, entryG_low (by omega)]
  exact fixedG_reg m0 0 r

theorem g0_5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi (by decide)

theorem g0_4 : g0 m0 4 = reg m0 .rsi := g0_reg .rsi (by decide)

theorem g0_3 : g0 m0 3 = reg m0 .rdx := g0_reg .rdx (by decide)

/-- **The entry's regions**: the return address and the jump table. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0, 8), (jtA, 156)] := by
  show [(g0 m0 17, 8), (g0 m0 18, 156)] = _
  rw [g0_17, g0_18]

/-- **The entry is well formed.** -/
theorem entry_wf (hpre : ValueColumnPre S m0) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hjm, hjnw, hjap⟩ := hpre.2.2.1
  change Mapped m0.dmem jtA 156 at hjm
  change NoWrap jtA 156 at hjnw
  change Apart jtA 156 (Statement.stackOf m0 S) (S + 8) at hjap
  obtain ⟨⟨hS0, hS1, hmapS⟩, -, -⟩ := hpre
  have hmapF : Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
    have := hmapS (S + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  unfold Apart Statement.stackOf at hjap
  rw [rsp_sub hS0] at hjap
  unfold NoWrap at hjnw
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hS1
    | 1, hb => cases hb; exact hjnw
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hjm
  · have hro' : r ∉ [1] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : ValueColumnPre S m0) :
    At2 k m0 0 NoOut NoH entry (PM m0) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2b (k := k) (Out := NoOut) (H := NoH) (P := PM m0) (entry_wf hpre) (fun w hw => by cases hw)
    (fun _ _ _ _ _ _ h => h) (fun q hq => by cases hq) ⟨rfl, fun _ => rfl⟩

/-- The contract's return. -/
def Post (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ValueColumnPost S m0 st.data

/-- **A `ret` leaf**: RAX and RDX are `valueColumnRs`'s. -/
theorem exit_post {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 0 NoOut NoH A (PM m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hex : exitOk 0 A.toCut Sy (.var 16) [] = true)
    (hv : OptIs (reg st'.data .rax) (reg st'.data .rdx)
      (valueColumnRs (reg m0 .rdi).toNat (reg m0 .rsi).toNat (reg m0 .rdx).toNat)) :
    Eventually (step1 Host.exe) (Post S m0) st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hex
  have hw : writesWithin Sy [] = true := by
    simp only [exitOk, Bool.and_eq_true] at hex
    exact hex.2
  have hs := hm.sameOutside_within hA.wf hw
  refine .done _ ⟨h1, h2, h3, hv, fun a _ => (hs a fun h => ?_).trans (hA.p.2 a), hm.df.trans hA.p.1⟩
  obtain ⟨q, hq, -⟩ := h
  cases hq

/-- A cut's register from a literal of the leaf. -/
theorem reg_lit {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData} {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy d) {r : Reg64} {x : Nat} (h : Sy.reg r = some (.lit x)) :
    reg d r = BitVec.ofNat 64 x :=
  hm.regs r _ h

/-- **An arm's `ret`**: the column `n`. -/
theorem arm_ret {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 0 NoOut NoH A (PM m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {n : Nat}
    (hr : retOk A Sy n = true) (hn : n < 2 ^ 64)
    (hv : valueColumnRs (reg m0 .rdi).toNat (reg m0 .rsi).toNat (reg m0 .rdx).toNat = some n) :
    Eventually (step1 Host.exe) (Post S m0) st' := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hr
  obtain ⟨⟨hex, hax⟩, hdx⟩ := hr
  refine exit_post hA hm hpc hex ?_
  rw [hv, reg_lit hm hax, reg_lit hm hdx]
  exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]⟩

/-- Memory unchanged over a walk that writes nothing. -/
theorem pm_next {A : Cut2} {g g' : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 0 NoOut NoH A (PM m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) : PM m0 g' st'.data := by
  have hs := hm.sameOutside_within hA.wf hw
  refine ⟨hm.df.trans hA.p.1, fun a => (hs a fun h => ?_).trans (hA.p.2 a)⟩
  obtain ⟨q, hq, -⟩ := h
  cases hq

omit [Host] in
/-- No range to cover: no dirty range, no heap. -/
theorem cov_nil {A B : Cut2} (hA : A.dirty = []) {env env' : Env} {g g' : Nat → BitVec 64} :
    ∀ a, InLim env (A.dirty ++ []) a ∨ NoH g a → InLim env' B.dirty a ∨ NoH g' a := by
  intro a h
  rcases h with ⟨q, hq, -⟩ | h
  · rw [hA] at hq
    cases hq
  · exact h.elim

omit [Host] in
/-- A 4-byte load is the word `wordOf` reads. -/
theorem load4 (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, Pair.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- **The jump table's entry `j` goes to arm `j`**: the loaded bytes and the ELF facts. -/
theorem jt_target (hpre : ValueColumnPre S m0) {env : Env} (hb : env.base 1 = jtA)
    (hmem : ∀ a, env.mem0.get? a = m0.dmem.get? a) {j : Nat} (hj : j < 39)
    (h19 : env.vars 19 = BitVec.ofNat 64 j) :
    (Sym.bin .add .W64 (.label ".LJTI1183_0") (.un (.sext .W32) .W64
      (.loadx 1 0 (.bin .mul .W64 (.var 19) (.lit 4)) 4))).eval env =
      (Kraken.label! (valueColumnArms.getD j "")).toBitVec := by
  obtain ⟨v, hword, hvt⟩ := hpre.2.2.2 j hj
  have hidx : ((Sym.bin .mul .W64 (.var 19) (.lit 4)).eval env).toNat = 4 * j := by
    show (BinOp.apply .mul .W64 (env.vars 19) (BitVec.ofNat 64 4)).toNat = _
    rw [h19]
    have h1 : j < 2 ^ 64 := Nat.lt_of_lt_of_le hj (by decide)
    have h2 : j * 4 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : j * 4 < 156) (by decide)
    simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide), Nat.mod_eq_of_lt h2]
    omega
  have hload : (Sym.loadx 1 0 (.bin .mul .W64 (.var 19) (.lit 4)) 4).eval env =
      BitVec.ofNat 64 v.toNat := by
    show env.load 1 (0 + _) 4 = _
    rw [hidx, load4, hb, Nat.zero_add, ← hword.2]
    exact congrArg _ (wordOf_congr fun i _ => hmem _)
  show BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI1183_0").toBitVec (UnOp.apply (.sext .W32) .W64 _) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : (BitVec.ofNat 64 v.toNat).setWidth 32 = v := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  exact hvt

/-- The arguments' values, as the ghosts of a cut hold them. -/
structure Args (m0 : MachineData) (g : Nat → BitVec 64) (x : Nat × Nat × Nat) : Prop where
  f : (reg m0 .rdi).toNat = x.1
  t : (reg m0 .rsi).toNat = x.2.1
  a : (reg m0 .rdx).toNat = x.2.2
  g5 : g 5 = BitVec.ofNat 64 x.1
  g4 : g 4 = BitVec.ofNat 64 x.2.1
  g3 : g 3 = BitVec.ofNat 64 x.2.2

/-- A leaf of an arm whose conditions the triple `x` contradicts. -/
theorem arm_refute {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {cs : List (SBool × Bool)}
    {x : Nat × Nat × Nat} (hx : Args m0 g x) (hc : CondsOk (A.envAt k g d) cs)
    (he : CondsOk (A.envAt k g d) cs =
      @CondsOk noLabelsV (envTA (g 5) (g 4) (g 3)) cs)
    (hd : condsTA cs x = false) : False := by
  have := ta_of (Q := fun _ => False) (L := [x]) hc he (fun y hy h => by
    rw [List.mem_singleton.mp hy, hd] at h; cases h) (List.mem_singleton_self _) hx.g5 hx.g4 hx.g3
  exact this

omit [Host] in
/-- The column of a triple. -/
theorem vc_of {g : Nat → BitVec 64} {x : Nat × Nat × Nat} {n : Nat} (hx : Args m0 g x)
    (h : valueColumnRs x.1 x.2.1 x.2.2 = some n) :
    valueColumnRs (reg m0 .rdi).toNat (reg m0 .rsi).toNat (reg m0 .rdx).toNat = some n := by
  rw [hx.f, hx.t, hx.a]
  exact h

/-- **The arm at directive 26.** -/
theorem arm26 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 26) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(42, 48, 2), (42, 50, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  rcases List.mem_cons.mp hxl with rfl | h
  · refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w26
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r26b (by decide) (vc_of hx (by decide +kernel)), trivial⟩
  · obtain rfl := List.mem_singleton.mp h
    refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w26
        ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r26a (by decide) (vc_of hx (by decide +kernel)),
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
        fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim, trivial⟩

/-- **The arm at directive 44.** -/
theorem arm44 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 44) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(50, 58, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w44 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r44 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **The arm at directive 60.** -/
theorem arm60 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 60) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(58, 62, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w60 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r60 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **The arm at directive 68.** -/
theorem arm68 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 68) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(62, 70, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w68 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r68 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **The arm at directive 36.** -/
theorem arm36 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 36) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(70, 78, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w36 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r36 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **The arm at directive 52.** -/
theorem arm52 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 52) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(78, 82, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w52 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r52 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **The arm at directive 76.** -/
theorem arm76 {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k)
    (hA : At2 k m0 0 NoOut NoH (tgt 76) (PM m0) g st) {x : Nat × Nat × Nat} (hxl : x ∈ [(80, 82, 0)])
    (hx : Args m0 g x) : Eventually (step1 Host.exe) (Post S m0) st := by
  obtain rfl := List.mem_singleton.mp hxl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w76 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨_, hc, _⟩ => (arm_refute hx hc rfl (by decide +kernel)).elim,
      fun st' ⟨hm, _, hpc⟩ => arm_ret hA hm hpc r76 (by decide) (vc_of hx (by decide +kernel)), trivial⟩

/-- **From the jump to an arm**: at the arm's cut. -/
theorem to_arm {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 0 NoOut NoH c22 (PM m0) g st)
    (hm : Match (c22.envAt k g st.data) w22.S0 st'.data) {T : Nat} (hT : T ∈ [26, 36, 44, 52, 60, 68, 76])
    (hpc : st'.pc = Host.addrOf (k + T)) :
    At2 k m0 0 NoOut NoH (tgt T) (PM m0) (gOf [] (c22.envAt k g st.data)) st' :=
  hA.next (B := tgt T) (H' := NoH) (P' := PM m0) hm hpc (σ := []) (p := 2) (lim := []) (t_edge T hT)
    (fresh2_none (by simp [tgt, mk]))
    (fun q hq => by simp [tgt, mk] at hq) (fun q hq => by simp [tgt, mk] at hq) (cov_nil rfl)
    (pm_next hA hm w22_within)

omit [Host] in
/-- A triple's `from`. -/
theorem from_mem {x : Nat × Nat × Nat} (h : x ∈ valueWordsRs) : x.1 ∈ [42, 50, 58, 62, 70, 78, 80] := by
  rw [valueWords_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The jump at directive 22** to the triple's arm. -/
theorem c22_step (hp : Placed code k) (hpre : ValueColumnPre S m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 0 NoOut NoH c22 (PM m0) g st)
    {x : Nat × Nat × Nat} (hxl : x ∈ valueWordsRs) (hx : Args m0 g x) (h19 : g 19 = BitVec.ofNat 64 (x.1 - 42)) :
    Eventually (step1 Host.exe) (Post S m0) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w22 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb : (c22.envAt k g st.data).base 1 = jtA := hA.m.labels ".LJTI1183_0" 1 rfl
  have hf := from_mem hxl
  have hj : x.1 - 42 < 39 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    omega
  have ht := jt_target hpre hb hA.p.2 hj h19
  have hpc' : st'.pc = Int64.ofBitVec ((Sym.bin .add .W64 (.label ".LJTI1183_0") (.un (.sext .W32) .W64
      (.loadx 1 0 (.bin .mul .W64 (.var 19) (.lit 4)) 4))).eval (c22.envAt k g st.data)) := hpc
  rw [ht, Int64.ofBitVec_toBitVec] at hpc'
  have hx' : Args m0 (gOf [] (c22.envAt k g st.data)) x := ⟨hx.f, hx.t, hx.a, hx.g5, hx.g4, hx.g3⟩
  rw [valueWords_eq] at hxl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
  rcases hxl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact arm26 hp (to_arm hA hm (T := 26) (by decide) (hpc'.trans (hp.label (j := 26) rfl))) (by decide) hx'
  · exact arm76 hp (to_arm hA hm (T := 76) (by decide) (hpc'.trans (hp.label (j := 76) rfl))) (by decide) hx'
  · exact arm26 hp (to_arm hA hm (T := 26) (by decide) (hpc'.trans (hp.label (j := 26) rfl))) (by decide) hx'
  · exact arm44 hp (to_arm hA hm (T := 44) (by decide) (hpc'.trans (hp.label (j := 44) rfl))) (by decide) hx'
  · exact arm60 hp (to_arm hA hm (T := 60) (by decide) (hpc'.trans (hp.label (j := 60) rfl))) (by decide) hx'
  · exact arm68 hp (to_arm hA hm (T := 68) (by decide) (hpc'.trans (hp.label (j := 68) rfl))) (by decide) hx'
  · exact arm36 hp (to_arm hA hm (T := 36) (by decide) (hpc'.trans (hp.label (j := 36) rfl))) (by decide) hx'
  · exact arm52 hp (to_arm hA hm (T := 52) (by decide) (hpc'.trans (hp.label (j := 52) rfl))) (by decide) hx'

omit [Host] in
/-- `from - 42` for a triple's `from`. -/
theorem sub42 {x : BitVec 64} {f : Nat} (hx : x.toNat = f) (hf : f ∈ [42, 50, 58, 62, 70, 78, 80]) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551574) x = BitVec.ofNat 64 (f - 42) := by
  have : x = BitVec.ofNat 64 f := by
    apply BitVec.eq_of_toNat_eq
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx ▸ x.isLt)]
  subst this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

omit [Host] in
theorem ofNat_toNat' (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- The entry's arguments. -/
theorem args0 : Args m0 (g0 m0) ((reg m0 .rdi).toNat, (reg m0 .rsi).toNat, (reg m0 .rdx).toNat) :=
  ⟨rfl, rfl, rfl, g0_5.trans (ofNat_toNat' _), g0_4.trans (ofNat_toNat' _), g0_3.trans (ofNat_toNat' _)⟩

/-- **From the entry to directive 22**, for a triple. -/
theorem to22 (hp : Placed code k) (hpre : ValueColumnPre S m0) {st' : MachineState}
    {Sy : SState} (hm : Match (entry.envAt k (g0 m0) m0) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 22))
    (he : edgeOk2 σ22 entry c22 2 Sy [] = true)
    (hxl : ((reg m0 .rdi).toNat, (reg m0 .rsi).toNat, (reg m0 .rdx).toNat) ∈ valueWordsRs) :
    Eventually (step1 Host.exe) (Post S m0) st' := by
  have hA := entry_at (k := k) hpre
  have h19 : gOf σ22 (entry.envAt k (g0 m0) m0) 19 = BitVec.ofNat 64 ((reg m0 .rdi).toNat - 42) :=
    sub42 (x := g0 m0 5) (by rw [g0_5]) (from_mem hxl)
  have hA22 := hA.next hm hpc (B := c22) (σ := σ22) (p := 2) (lim := []) he (fresh2_none (by simp [c22, mk]))
    (fun q hq => by simp [c22, mk] at hq) (fun q hq => by
      simp only [c22, mk, List.mem_singleton] at hq
      subst hq
      show (gOf σ22 (entry.envAt k (g0 m0) m0) 19).toNat < 39
      rw [h19, BitVec.toNat_ofNat]
      have := from_mem hxl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      have : (reg m0 .rdi).toNat - 42 < 39 := by omega
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this)
    (cov_nil rfl) (pm_next hA hm (edgeOk2_within he))
  exact c22_step hp hpre hA22 hxl ⟨args0.f, args0.t, args0.a, args0.g5, args0.g4, args0.g3⟩ h19

theorem vars_le {t f : Nat} {env : Env} (h5 : env.vars 5 = BitVec.ofNat 64 f) (h4 : env.vars 4 = BitVec.ofNat 64 t)
    (hf : f < 2 ^ 64) (ht : t < 2 ^ 64) (hc : (SBool.not (.cmp .ult .W64 (.var 5) (.var 4))).eval env = false) :
    f < t := by
  rw [c1_eval, h5, h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt ht] at hc
  simpa using hc

theorem vars_ge {t f : Nat} {env : Env} (h5 : env.vars 5 = BitVec.ofNat 64 f) (h4 : env.vars 4 = BitVec.ofNat 64 t)
    (hf : f < 2 ^ 64) (ht : t < 2 ^ 64) (hc : (SBool.not (.cmp .ult .W64 (.var 5) (.var 4))).eval env = true) :
    t ≤ f := by
  rw [c1_eval, h5, h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt ht] at hc
  simpa using hc

/-- **`value_column` meets its contract**, given its code placed and its jump table's ELF facts. -/
theorem valueColumn_spec (hp : Placed code k) : ValueColumnSpec S := by
  intro m0 hpre
  have hl : Kraken.label! valueColumnLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  show Eventually (step1 Host.exe) (Post S m0) ⟨m0, Host.addrOf k⟩
  have hA := entry_at (k := k) hpre
  have hargs := hpre.2.1
  have hx := args0 (m0 := m0)
  have hf := (reg m0 .rdi).isLt
  have ht := (reg m0 .rsi).isLt
  -- the conditions in the first two cases
  have hlt : ∀ {d : MachineData}, ((SBool.not (.cmp .ult .W64 (.var 5) (.var 4))).eval
      (entry.envAt k (g0 m0) d) = false) → (reg m0 .rdi).toNat < (reg m0 .rsi).toNat := fun h =>
    vars_le hx.g5 hx.g4 hf ht h
  have hc2 : ∀ {d : MachineData}, (reg m0 .rdi).toNat % 8 = 0 →
      (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 5) (.lit 7)) (.lit 0))).eval (entry.envAt k (g0 m0) d) = false :=
    fun h => c2_eval _ (by show (g0 m0 5).toNat % 8 = 0; rw [g0_5]; exact h)
  have hc3 : ∀ {d : MachineData}, (reg m0 .rsi).toNat = (reg m0 .rdi).toNat + 8 → (reg m0 .rdx).toNat = 0 →
      (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.bin .xor .W64 (.bin .add .W64 (.var 5) (.lit 8)) (.var 4))
        (.var 3)) (.lit 0))).eval (entry.envAt k (g0 m0) d) = false := fun h4 h3 => by
    refine c3_eval _ ?_ ?_
    · show g0 m0 4 = g0 m0 5 + BitVec.ofNat 64 8
      rw [g0_4, g0_5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h4, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (h4 ▸ ht)]
    · show g0 m0 3 = 0
      rw [g0_3]
      exact BitVec.eq_of_toNat_eq h3
  have hno : ∀ {cs : List (SBool × Bool)} {d : MachineData}, CondsOk (entry.envAt k (g0 m0) d) cs →
      CondsOk (entry.envAt k (g0 m0) d) cs = @CondsOk noLabelsV (envTA (g0 m0 5) (g0 m0 4) (g0 m0 3)) cs →
      (∀ x ∈ valueWordsRs, condsTA cs x = true → False) →
      ((reg m0 .rdi).toNat, (reg m0 .rsi).toNat, (reg m0 .rdx).toNat) ∈ valueWordsRs → False :=
    fun hc he hq hxl => ta_of (Q := fun _ => False) hc he hq hxl hx.g5 hx.g4 hx.g3
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an empty range
    have hle : (reg m0 .rsi).toNat ≤ (reg m0 .rdi).toNat := vars_ge hx.g5 hx.g4 hf ht hc.1
    refine exit_post hA hm hpc e0_exit ?_
    simp only [valueColumnRs, ge_iff_le, hle, ite_true]
    exact reg_lit hm e0_regs
  · -- the panic past the table
    rcases hargs with h1 | ⟨h8, -⟩ | h3w
    · exact absurd (hlt hc.2.2.1) (by omega)
    · exact absurd hc.2.1 (by simp [hc2 h8])
    · exact (hno hc rfl (by rw [valueWords_eq]; decide +kernel) h3w).elim
  · -- directive 22, `from` not aligned
    rcases hargs with h1 | ⟨h8, -⟩ | h3w
    · exact absurd (hlt hc.2.2.1) (by omega)
    · exact absurd hc.2.1 (by simp [hc2 h8])
    · exact to22 hp hpre hm hpc e2_edge h3w
  · -- the panic past the table
    rcases hargs with h1 | ⟨h8, h4, h3⟩ | h3w
    · exact absurd (hlt hc.2.2.2.1) (by omega)
    · exact absurd hc.2.1 (by simp [hc3 h4 h3])
    · exact (hno hc rfl (by rw [valueWords_eq]; decide +kernel) h3w).elim
  · -- directive 22, not a whole lane
    rcases hargs with h1 | ⟨h8, h4, h3⟩ | h3w
    · exact absurd (hlt hc.2.2.2.1) (by omega)
    · exact absurd hc.2.1 (by simp [hc3 h4 h3])
    · exact to22 hp hpre hm hpc e4_edge h3w
  · -- an aligned lane
    rcases hargs with h1 | ⟨h8, h4, h3⟩ | h3w
    · exact absurd (hlt hc.2.2.1) (by omega)
    · obtain ⟨hax, hdx⟩ := e5_regs
      refine exit_post hA hm hpc e5_exit ?_
      have hn : ¬ (reg m0 .rdi).toNat + 8 ≤ (reg m0 .rdi).toNat := by omega
      simp only [valueColumnRs, ge_iff_le, h8, h4, h3, and_self, ite_true, hn, ite_false]
      refine ⟨reg_lit hm hax, ?_⟩
      rw [show reg st'.data .rdx = _ from hm.regs .rdx _ hdx]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 18) (BinOp.apply .shr .W64 (g0 m0 5) (BitVec.ofNat 64 3))).toNat = _
      rw [g0_5]
      have hk : keccakInRs = 18 := by decide +kernel
      have hs : 2 ^ shiftCount Width.W64 (3#64) = 8 := by decide
      have hd : (reg m0 .rdi).toNat / 8 < 2 ^ 61 := Nat.div_lt_of_lt_mul (by simpa using hf)
      simp [BinOp.apply, low, ext, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hk, hs]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd 18) (by decide)
    · exact (hno hc rfl (by rw [valueWords_eq]; decide +kernel) h3w).elim

#guard_axioms valueColumn_spec

end

end

end ProverAsm.Bus.X64.LayoutTables.VC
