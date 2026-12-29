module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Walk
import Elf.X64.Sym.Sound.VecOps
import Elf.X64.Sym.ReplaceLow
import ProverAsm.Heavy

/-!
# A walk with the pack, the minimum and the maximum of known vectors

The executor has no `vpackssdw`, `vpacksswb`, `vpminub`, `vpmaxub` and `vphminposuw`. The filter of the columns uses
them on vectors whose lanes are all numbers. `stepX` computes the machine's own operation on these numbers. `runX` is
`run` with these steps, `At2.walkX` its soundness, and `lit_ok` the one fact about lanes that is necessary. It also
decides a condition on a register's low byte when only that byte is known (`bval`).
-/

namespace NativeRustcX64.Sym.Known

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The number whose `n` lanes are `ls`, if all are literals. -/
def litV (ls : List Sym) : Nat → Nat → Option Nat
  | 0, _ => some 0
  | n + 1, j => match vlaneAt ls j, litV ls n (j + 1) with
    | .lit x, some y => some (x % 2 ^ 64 + 2 ^ 64 * y)
    | _, _ => none

/-- The lanes of a vector. -/
def lanesOf {b : Nat} (n : Nat) (x : BitVec b) : List Sym := mkLanes n fun j ↦ .lit (x.toNat / 2 ^ (64 * j) % 2 ^ 64)

def lit1 (w : AvxWidth) (f : w.type → w.type) (la : List Sym) : Option (List Sym) :=
  match litV la (vlanes w) 0 with
  | some x => some (lanesOf (vlanes w) (f (BitVec.ofNat _ x)))
  | none => none

def lit2 (w : AvxWidth) (f : w.type → w.type → w.type) (la lb : List Sym) : Option (List Sym) :=
  match litV la (vlanes w) 0, litV lb (vlanes w) 0 with
  | some x, some y => some (lanesOf (vlanes w) (f (BitVec.ofNat _ x) (BitVec.ofNat _ y)))
  | _, _ => none

/-- One of the instructions, on numbers. -/
def stepX : Directive → SState → Option (SState × Exit)
  | .instr (.avx .W64 .W256 (.vpackss .W16 dst a b)), S =>
    VStep.vex2 (lit2 .W256 (BitVec.pack (simdW := .W256) Width.W16.toLaneWidth (BitVec.signedSaturate _))) dst a b S
  | .instr (.avx .W64 .W256 (.vpackss .W8 dst a b)), S =>
    VStep.vex2 (lit2 .W256 (BitVec.pack (simdW := .W256) Width.W8.toLaneWidth (BitVec.signedSaturate _))) dst a b S
  | .instr (.avx .W64 .W128 (.vpmaxu .W8 dst a b)), S =>
    VStep.vex2 (lit2 .W128 (BitVec.packedBinOp (simdW := .W128) Width.W8.toLaneWidth
      fun x y ↦ if x.ult y then y else x)) dst a b S
  | .instr (.avx .W64 .W128 (.vpminu .W8 dst a b)), S =>
    VStep.vex2 (lit2 .W128 (BitVec.packedBinOp (simdW := .W128) Width.W8.toLaneWidth
      fun x y ↦ if x.ult y then x else y)) dst a b S
  | .instr (.avx .W64 .W128 (.vphminposuw dst a)), S => VStep.vex1 (lit1 .W128 BitVec.minPosWords) dst a S
  | _, _ => none

/-- The low byte of a value, if it is known. -/
def lo8 : Sym → Option (BitVec 8)
  | .lit n => some (BitVec.ofNat 8 n)
  | .bin .merge .W8 _ b => lo8 b
  | .bin .and .W8 a b => match lo8 a, lo8 b with
    | some x, some y => some (x &&& y)
    | _, _ => none
  | _ => none

/-- A condition that is known. -/
def bval : SBool → Option Bool
  | .lit b => some b
  | .not c => match bval c with
    | some v => some !v
    | none => none
  | .cmp .eq .W8 a b => match lo8 a, lo8 b with
    | some x, some y => some (x == y)
    | _, _ => none
  | _ => none

/-- `walk` with the steps `stepX` and the conditions `bval`. -/
def walkX (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    Nat → List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | fuel + 1, cs, i, d :: ds, S =>
    match stepD d S with
    | some (S', .fall) => goOn cuts (walkX code jt cuts fuel) cs (i + 1) ds S'
    | some (S', .jump l) => goTo code jt cuts (walkX code jt cuts fuel) cs i ds l S'
    | some (S', .cond c l) =>
      match bval c with
      | some true => goTo code jt cuts (walkX code jt cuts fuel) cs i ds l S'
      | some false => goOn cuts (walkX code jt cuts fuel) cs (i + 1) ds S'
      | none =>
        match goTo code jt cuts (walkX code jt cuts fuel) ((c, true) :: cs) i ds l S',
          goOn cuts (walkX code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
        | some a, some b => some (a ++ b)
        | _, _ => none
    | some (S', .call l) => some [⟨cs, S', .call l (i + 1)⟩]
    | some (_, _) => none
    | none =>
      match stepX d S with
      | some (S', .fall) => goOn cuts (walkX code jt cuts fuel) cs (i + 1) ds S'
      | _ => some [⟨cs, S, .stuck i⟩]

def runX (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) (S : SState) :
    Option (List Leaf) := walkX code jt cuts 100000 [] i (dropN i code) S

end

public section

variable [Host] {env : Env}

omit [Host] in
theorem litV_lane {ls : List Sym} : ∀ {n j x : Nat}, litV ls n j = some x → ∀ i < n, ∃ y,
    vlaneAt ls (j + i) = .lit y ∧ x / 2 ^ (64 * i) % 2 ^ 64 = y % 2 ^ 64
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, x, h, i, hi => by
    unfold litV at h
    split at h
    · rename_i a b ha hb
      cases h
      cases i with
      | zero =>
        refine ⟨a, ha, ?_⟩
        rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_mod]
      | succ i =>
        obtain ⟨y, h1, h2⟩ := litV_lane hb i (by omega)
        refine ⟨y, by rw [show j + (i + 1) = j + 1 + i by omega]; exact h1, ?_⟩
        rw [show 64 * (i + 1) = 64 + 64 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
        exact h2
    · cases h

omit [Host] in
theorem lane_num {b : Nat} (x : BitVec b) (j : Nat) :
    lane64 x j = BitVec.ofNat 64 (x.toNat / 2 ^ (64 * j) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [lane64, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_mod]

omit [Host] in
/-- **A vector of literal lanes is the number.** -/
theorem lit_ok [Kraken.Labels] {env : Env} {w : AvxWidth} {ls : List Sym} {a : w.type} {x : Nat}
    (h : litV ls (vlanes w) 0 = some x) (ha : VecOk env ls a) : a = BitVec.ofNat _ x := by
  have hb : w.bits = 64 * vlanes w := by cases w <;> rfl
  have hl : ∀ j < vlanes w, lane64 a j = lane64 (BitVec.ofNat w.bits x) j := fun j hj ↦ by
    obtain ⟨y, h1, h2⟩ := litV_lane h j hj
    rw [Nat.zero_add] at h1
    rw [ha j (by rw [hb]; omega), h1, lane_num, BitVec.toNat_ofNat]
    show BitVec.ofNat 64 y = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, ← h2, hb]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_mod_two_pow]
    by_cases hi : i < 64
    · rw [decide_eq_true (show i + 64 * j < 64 * vlanes w by omega), Bool.true_and]
    · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 64 < vlanes w := by omega
  have := congrArg (·.getLsbD (i % 64)) (hl (i / 64) hj)
  simp only [lane64, BitVec.getLsbD_extractLsb', show i % 64 < 64 by omega, decide_true, Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega] at this
  exact this

omit [Host] in
theorem lanes_ok [Kraken.Labels] {env : Env} {w : AvxWidth} (x : w.type) : VecOk env (lanesOf (vlanes w) x) x :=
    VecOk.mkLanes (vlanes w) (bits_eq_lanes w) fun j _ ↦ lane_num x j

omit [Host] in
theorem lit1_ok [Kraken.Labels] {env : Env} {w : AvxWidth} (f : w.type → w.type) (la r : List Sym) (a : w.type)
    (h : lit1 w f la = some r) (ha : VecOk env la a) : VecOk env r (f a) := by
  unfold lit1 at h
  split at h
  · rename_i x hx
    cases h
    rw [lit_ok hx ha]
    exact lanes_ok _
  · cases h

omit [Host] in
theorem lit2_ok [Kraken.Labels] {env : Env} {w : AvxWidth} (f : w.type → w.type → w.type) (la lb r : List Sym)
    (a b : w.type) (h : lit2 w f la lb = some r) (ha : VecOk env la a) (hb : VecOk env lb b) : VecOk env r (f a b) := by
  unfold lit2 at h
  split at h
  · rename_i x y hx hy
    cases h
    rw [lit_ok hx ha, lit_ok hy hb]
    exact lanes_ok _
  · cases h

/-- **A step on numbers is sound.** -/
theorem stepX_ok {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k) {S S' : SState}
    {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (h : stepX d S = some (S', x)) :
    Eventually (step1 Host.exe) (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
      ⟨m, Host.addrOf k⟩ := by
  suffices h : Eventually (step1Env env Host.exe) (fun st ↦ Match env S' st.data ∧ PcOk env x (Host.addrOf k.succ) st)
      ⟨m, Host.addrOf k⟩ from h.step1
  apply Host.eventually_of_interpE hdp
  unfold stepX at h
  split at h
  · exact vex2_ok _ (lit2_ok _) hwf hm h ⟨Host.addrOf k, Host.addrOf k.succ⟩
  · exact vex2_ok _ (lit2_ok _) hwf hm h ⟨Host.addrOf k, Host.addrOf k.succ⟩
  · exact vex2_ok _ (lit2_ok _) hwf hm h ⟨Host.addrOf k, Host.addrOf k.succ⟩
  · exact vex2_ok _ (lit2_ok _) hwf hm h ⟨Host.addrOf k, Host.addrOf k.succ⟩
  · exact vex1_ok _ (lit1_ok _) hwf hm h ⟨Host.addrOf k, Host.addrOf k.succ⟩
  · cases h

omit [Host] in
theorem lo8_ok [Kraken.Labels] {env : Env} (e : Sym) : ∀ {v : BitVec 8}, lo8 e = some v →
    (e.eval env).setWidth 8 = v := by
  fun_induction lo8 e with
  | case1 n =>
    intro v h
    cases h
    exact BitVec.setWidth_ofNat_of_le (by decide) n
  | case2 a b ih =>
    intro v h
    exact (setWidth_replaceLow _ _).trans (ih h)
  | case3 a b x y hy hx iha ihb =>
    intro v h
    cases h
    show (((a.eval env).setWidth 8 &&& (b.eval env).setWidth 8).setWidth 64).setWidth 8 = _
    rw [iha hx, ihb hy, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  | case4 =>
    intro v h
    cases h
  | case5 =>
    intro v h
    cases h

omit [Host] in
theorem bval_ok [Kraken.Labels] {env : Env} (c : SBool) : ∀ {v : Bool}, bval c = some v → c.eval env = v := by
  fun_induction bval c with
  | case1 b =>
    intro v h
    cases h
    rfl
  | case2 c w hw ih =>
    intro v h
    cases h
    show (!c.eval env) = _
    rw [ih hw]
  | case3 =>
    intro v h
    cases h
  | case4 a b x y hy hx =>
    intro v h
    cases h
    show ((a.eval env).setWidth 8 == (b.eval env).setWidth 8) = _
    rw [lo8_ok a hx, lo8_ok b hy]
  | case5 =>
    intro v h
    cases h
  | case6 =>
    intro v h
    cases h

variable {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **The walk is sound.** -/
theorem walkX_ok (hp : Placed code k) (hwf : env.WFRo) :
    ∀ fuel, RecOk env code k (walkX code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; cases h
  | succ fuel ih =>
    intro cs i ds S lv h hds hret hcs m hm
    cases ds with
    | nil => cases h
    | cons d ds =>
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := by
        have h1 : ds = (code.drop i).drop 1 := by rw [hds]; rfl
        rw [h1, List.drop_drop]
      simp only [walkX] at h
      split at h
      · rename_i S' hd
        refine Eventually.bind (stepD_ok_ro hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ ↦ ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_ok ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact Eventually.bind (stepD_ok_ro hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ ↦
          goTo_ok hp ih hds' h hret hcs hm1 hpc
      · rename_i S' c l hd
        refine Eventually.bind (stepD_ok_ro hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ ↦ ?_
        simp only [PcOk] at hpc
        split at h
        · rename_i hv
          simp only [bval_ok c hv, ↓reduceIte] at hpc
          exact goTo_ok hp ih hds' h hret hcs hm1 hpc
        · rename_i hv
          simp only [bval_ok c hv, Bool.false_eq_true, ↓reduceIte] at hpc
          obtain ⟨m1, pc⟩ := st
          simp only at hpc
          subst hpc
          exact goOn_ok ih h hds' hret hcs hm1
        split at h
        · rename_i a b ha hb
          cases h
          cases hc : c.eval env
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
            obtain ⟨m1, pc⟩ := st
            simp only at hpc
            subst hpc
            exact (goOn_ok ih hb hds' (fun lf h ↦ hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1).mono
              fun _ ⟨lf, hlf, h⟩ ↦ ⟨lf, List.mem_append_right _ hlf, h⟩
          · simp only [hc, ↓reduceIte] at hpc
            exact (goTo_ok hp ih hds' ha (fun lf h ↦ hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1 hpc).mono
              fun _ ⟨lf, hlf, h⟩ ↦ ⟨lf, List.mem_append_left _ hlf, h⟩
        · cases h
      · rename_i S' l hd
        cases h
        exact (stepD_ok_ro hk hwf hm hd fun _ _ ↦ hret _ (List.mem_singleton_self _)).mono
          fun st ⟨hm1, hpc⟩ ↦ ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · cases h
      · split at h
        · rename_i S' hd
          refine Eventually.bind (stepX_ok hk hwf hm hd) fun st ⟨hm1, hpc⟩ ↦ ?_
          obtain ⟨m1, pc⟩ := st
          simp only [PcOk] at hpc
          subst hpc
          exact goOn_ok ih h hds' hret hcs hm1
        · cases h
          exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **A walk run from a cut**, as `At2.walk`. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.walkX {A : Cfg.Cut2} {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hp : Placed code k)
    (hA : Cfg.At2 k m0 fsz Out H A P g st rel) {lv : List Leaf} (hw : runX code jt cuts A.i A.S = some lv)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk (A.envAt k g st.data) k) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hpc := hA.pc
  have hm := hA.m
  have hwf := hA.wf
  revert hret cont hwf hm
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  intro hret cont hm hwf
  exact Eventually.bind (walkX_ok hp hwf _ [] _ _ _ lv hw (dropN_eq _ code).symm hret trivial d hm)
    fun st' ⟨lf, hlf, h⟩ ↦ cont lf hlf st' h

end

#guard_axioms stepX_ok
#guard_axioms walkX_ok

end NativeRustcX64.Sym.Known
