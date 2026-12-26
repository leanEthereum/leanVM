module

public import ProverX64V3Clmul.Mle.EvalPar.Layout
public import ProverX64V3Clmul.Pool.MleEvalPar.Entry
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s combine of the slots (x86-64)

From the dispatch's end (directive 340): `IN_TASK` cleared, XMM3 and RBX zero (`wDone`), then the
slots folded into them in worker order, two at a time (`wComb2`, `wBody`, two `VPCMPGTQ`s, `wBody3`)
and the last one alone when `T` is odd (`wComb1`, a `VPCMPGTQ`, `wComb1b`), to the frees
(directive 447): `comb_spec`. A slot's tag selects its value by a mask, the sign of the tag's low
bit moved to the top (`maskS`, `mask_eval`): the running value is the XOR of the slots' values
(`slotVal`), `accOf`, its low two limbs XMM3's lanes and its third RBX.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

/-! ## Values -/

public section

/-- The XOR of the first `n` slots' values at `sl`. -/
def accOf (d : DataMem) (sl : BitVec 64) (n : Nat) : BitVec 192 :=
  fold (fun a b ↦ a ^^^ b) 0 ((List.range n).map fun w ↦ slotVal d (sl + BitVec.ofNat 64 (128 * w)))

/-- The two low limbs of a 192-bit value, XMM3's lanes. -/
def lanes2 (v : BitVec 192) : List (BitVec 64) := [v.extractLsb' 0 64, v.extractLsb' 64 64]

/-- A vector register that is zero. -/
def Zero512 (z : BitVec 512) : Prop := ∀ j, 64 * j < 512 → lane64 z j = 0

/-- A vector register holding `v`'s two low limbs, zero above. -/
def Z3 (z : BitVec 512) (v : BitVec 192) : Prop :=
  ∀ j, 64 * j < 512 → lane64 z j = (lanes2 v).getD j 0

theorem Z3.lane0 {z : BitVec 512} {v : BitVec 192} (h : Z3 z v) : lane64 z 0 = v.extractLsb' 0 64 :=
  h 0 (by decide)

theorem Z3.lane1 {z : BitVec 512} {v : BitVec 192} (h : Z3 z v) : lane64 z 1 = v.extractLsb' 64 64 :=
  h 1 (by decide)

theorem accOf_zero (d : DataMem) (sl : BitVec 64) : accOf d sl 0 = 0 := by
  simp [accOf, fold]

theorem accOf_succ (d : DataMem) (sl : BitVec 64) (n : Nat) :
    accOf d sl (n + 1) = accOf d sl n ^^^ slotVal d (sl + BitVec.ofNat 64 (128 * n)) := by
  simp only [accOf, fold, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil]

/-- The dispatcher's combine is the running value of all `T` slots. -/
theorem combine_eq_accOf (y : MleLayout) (d : DataMem) :
    combine (fun a b ↦ a ^^^ b) 0 y.T (slotVals y d) = accOf d y.slots y.T := by
  simp only [combine, accOf]
  congr 1
  refine List.map_congr_left fun w hw ↦ ?_
  rw [List.mem_range] at hw
  simp [slotVals, hw, MleLayout.slot]

theorem shl63_msb (x : BitVec 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 63)).msb = decide (x.toNat % 2 = 1) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 63) = 63 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
  have h0 : x[0] = decide (x.toNat % 2 = 1) := by
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.testBit_toNat, Nat.testBit_zero]
  simpa using h0

/-- **The mask of a tag**: all ones when its low bit is set, else zero. -/
theorem mask_eval [Kraken.Labels] (env : Env) (s : Sym) :
    (maskS s).eval env = if (s.eval env).toNat % 2 = 1 then BitVec.allOnes 64 else 0 := by
  simp only [maskS, Sym.eval, SBool.eval, low_W64, shl63_msb]
  by_cases h : (s.eval env).toNat % 2 = 1
  · simp only [h, decide_true, ite_true]; rfl
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]; rfl

/-- **A lane after a slot**: its limb under the tag's mask, XORed into the running lane. -/
theorem laneS_eval [Kraken.Labels] (env : Env) (t v a : Sym) :
    (laneS t v a).eval env =
      (if (t.eval env).toNat % 2 = 1 then v.eval env else 0) ^^^ a.eval env := by
  simp only [laneS, Sym.eval, BinOp.apply, low_W64, ext_W64, mask_eval]
  split
  · rw [BitVec.allOnes_and]
  · simp

theorem word192_toNat (d : DataMem) (a : BitVec 64) : (word192 d a).toNat = wordOf d a 24 := by
  rw [word192, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d a 24
  norm_num at this ⊢
  omega

/-- **A slot's limb**: limb `j` of its value is its word `1 + j` under its tag. -/
theorem slotVal_limb {d : DataMem} {a : BitVec 64} (hm : Mapped d (a + 8#64) 24) {j : Nat} (hj : j < 3) :
    (slotVal d a).extractLsb' (64 * j) 64 =
      if wordOf d a 8 % 2 = 1 then BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 + 8 * j)) 8) else 0 := by
  unfold slotVal
  split
  · rw [← ProverX64V3Clmul.Pool.MleEvalPar.lane_of_wordAt24 (d := d) (a := a + 8#64) ⟨hm, (word192_toNat d _).symm⟩ j hj,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, FillDbl.addr_ofNat_add]
  · simp

end

/-! ## The loop's state -/

@[expose] public section

/-- **At the combine loop** (directive 378) after `j` pairs: RCX the next pair, RAX the pairs' slots
left, R9 `128 (T - 1)`, R13 the slots, the running value `accOf d sl (2 j)` in XMM3 and RBX, XMM0
and XMM1 zero; memory `d`. -/
structure AtLoop [Host] (k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d : DataMem) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 378)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  mem : st.data.dmem = d
  rcx : reg st.data .rcx = sl + BitVec.ofNat 64 (256 * j)
  rax : reg st.data .rax = BitVec.ofNat 64 (2 * (T / 2) - 2 * j)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (128 * (T - 1))
  r13 : reg st.data .r13 = sl
  rbx : reg st.data .rbx = (accOf d sl (2 * j)).extractLsb' 128 64
  z3 : Z3 (st.data.zmms.get512 .mm3) (accOf d sl (2 * j))
  z0 : Zero512 (st.data.zmms.get512 .mm0)
  z1 : Zero512 (st.data.zmms.get512 .mm1)
  lt : 2 * j + 2 ≤ 2 * (T / 2)

/-- **At the last slot** (directive 431, `T` odd): RDX the slot, the first `T - 1` slots' value in
XMM3 and RBX, XMM0 zero. -/
structure AtOdd [Host] (k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 431)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  mem : st.data.dmem = d
  rdx : reg st.data .rdx = sl + BitVec.ofNat 64 (128 * (T - 1))
  r13 : reg st.data .r13 = sl
  rbx : reg st.data .rbx = (accOf d sl (T - 1)).extractLsb' 128 64
  z3 : Z3 (st.data.zmms.get512 .mm3) (accOf d sl (T - 1))
  z0 : Zero512 (st.data.zmms.get512 .mm0)
  odd : T % 2 = 1

/-- **At the frees** (directive 447): all `T` slots' value in XMM3 and RBX. -/
structure AtEnd [Host] (k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 447)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  mem : st.data.dmem = d
  r13 : reg st.data .r13 = sl
  rbx : reg st.data .rbx = (accOf d sl T).extractLsb' 128 64
  z3 : Z3 (st.data.zmms.get512 .mm3) (accOf d sl T)

/-- The combine's geometry: the frame and the slots mapped, not wrapping around, apart. -/
structure CGeo [Kraken.Labels] (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d : DataMem) : Prop where
  fm : Mapped d (fb m0) 312
  fnw : NoWrap (fb m0) 312
  sm : Mapped d sl (128 * T)
  snw : NoWrap sl (128 * T)
  ap : Apart (fb m0) 312 sl (128 * T)
  T1 : 1 ≤ T

end


/-! ## Vector registers in a walk's state -/

public section

theorem vlookup_allOf {P : RegMm → List Sym → Prop} :
    ∀ {V : List (RegMm × List Sym)}, AllOf (fun p ↦ P p.1 p.2) V →
      ∀ {r : RegMm} {ls : List Sym}, vlookup r V = some ls → P r ls
  | [], _, _, _, h => by cases h
  | (r', l') :: V, ⟨h1, h2⟩, r, ls, h => by
    unfold vlookup at h
    split at h
    · rename_i he
      subst he
      cases h
      exact h1
    · exact vlookup_allOf h2 h

/-- **Known vector registers** may be added to a state the machine meets. -/
theorem _root_.NativeRustcX64.Sym.Match.withVregs [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {V : List (RegMm × List Sym)} (hV : AllOf (fun p ↦ VecOk env p.2 (m.zmms.get512 p.1)) V) :
    Match env { S with vregs := V } m :=
  { hm with vregs := fun _ _ h ↦ vlookup_allOf (P := fun r ls ↦ VecOk env ls (m.zmms.get512 r)) hV h }

theorem vecOk_zero [Kraken.Labels] {env : Env} {z : BitVec 512} (h : Zero512 z) :
    VecOk env [.lit 0, .lit 0] z := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | _ | j <;> rfl

theorem zero_of_vecOk [Kraken.Labels] {env : Env} {z : BitVec 512} (h : VecOk env [.lit 0, .lit 0] z) :
    Zero512 z := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | _ | j <;> rfl

/-- XMM3 holding `v`, as a walk's state of its two lanes sees it. -/
theorem vecOk_z3 [Kraken.Labels] {m : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {v : BitVec 192} (h : Z3 (m.zmms.get512 .mm3) v) :
    VecOk (Env.ofMachine m regions vars ret) (atoms2 .mm3) (m.zmms.get512 .mm3) := fun j hj ↦ by
  rcases j with _ | _ | j
  · rfl
  · rfl
  · rw [h _ hj]
    rfl

/-- XMM3 holding `v`, as a walk's state of its two lanes sees it, in any environment of the machine's
vector registers. -/
theorem vecOk_atoms_z3 [Kraken.Labels] {env : Env} {z : BitVec 512} {v : BitVec 192}
    (henv : env.zmms .mm3 = z) (h : Z3 z v) : VecOk env (atoms2 .mm3) z := fun j hj ↦ by
  subst henv
  rcases j with _ | _ | j
  · rfl
  · rfl
  · rw [h _ hj]
    rfl

/-- XMM3's lanes from a walk's state of its two lanes. -/
theorem z3_of_vecOk [Kraken.Labels] {env : Env} {z : BitVec 512} {a b : Sym} {v : BitVec 192}
    (h : VecOk env [a, b] z) (ha : a.eval env = v.extractLsb' 0 64) (hb : b.eval env = v.extractLsb' 64 64) :
    Z3 z v := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | _ | j
  · exact ha
  · exact hb
  · rfl

/-- XMM3 kept by a walk whose state names its two lanes as at the walk's start. -/
theorem z3_keep [Kraken.Labels] {m : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {z : BitVec 512} {v : BitVec 192}
    (h : VecOk (Env.ofMachine m regions vars ret) (atoms2 .mm3) z) (hz : Z3 (m.zmms.get512 .mm3) v) :
    Z3 z v := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | _ | j
  · exact hz 0 hj
  · exact hz 1 hj
  · rfl

end

/-! ## Values the walks compute -/

public section

theorem eq8_and1 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem msb8_r9 (n : Nat) :
    (low .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (128 * n)) (BitVec.ofNat 64 (128 * n)))).msb =
      decide (n % 2 = 1) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem sub2_eq0 {x : Nat} (hx : x < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (BitVec.ofNat 64 x))
      (BitVec.ofNat 64 0) = decide (x = 2) := by
  rw [Trace.add_ofNat_apply, show BitVec.ofNat 64 (18446744073709551614 + x) =
    BitVec.ofNat 64 ((18446744073709551614 + x) % 2 ^ 64) from BitVec.eq_of_toNat_eq (by simp),
    Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

theorem sub2_apply {x : Nat} (hx : 2 ≤ x) (hx' : x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (x - 2) := by
  rw [Trace.add_ofNat_apply]
  exact BitVec.eq_of_toNat_eq (by simp; omega)

theorem toNat_wordOf8 (d : DataMem) (a : BitVec 64) :
    (BitVec.ofNat 64 (wordOf d a 8)).toNat = wordOf d a 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d a 8
  norm_num at this ⊢
  omega

theorem xor_limb (a b : BitVec 192) (o : Nat) :
    (a ^^^ b).extractLsb' o 64 = a.extractLsb' o 64 ^^^ b.extractLsb' o 64 :=
  BitVec.extractLsb'_xor

end

/-! ## The loop -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {sl : BitVec 64} {T : Nat} {d : DataMem}

theorem CGeo.sub {g : CGeo m0 sl T d} {o n : Nat} (h : o + n ≤ 128 * T) (hn : 0 < n) :
    Mapped d (sl + BitVec.ofNat 64 o) n ∧ NoWrap (sl + BitVec.ofNat 64 o) n ∧
      Apart (fb m0) 312 (sl + BitVec.ofNat 64 o) n := by
  have hsnw := g.snw
  unfold NoWrap at hsnw
  refine ⟨fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact g.sm _ (by omega),
    by unfold NoWrap; rw [toNat_add (by omega)]; omega, ?_⟩
  have hap := g.ap
  have hfnw := g.fnw
  unfold Apart at hap ⊢
  unfold NoWrap at hfnw
  rw [toNat_add (by omega)]
  omega

/-- A slot's words read in a walk's region at the slot's pair. -/
theorem load_slot {env : Env} {b : BitVec 64} (hb : env.base 1 = b) (hd : env.mem0 = d)
    (hm : Mapped d b 256) {o : Nat} (ho : o + 8 ≤ 256) :
    env.load 1 o 8 = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) :=
  Trace.eval_load ⟨by rw [hd, hb]; exact fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact hm _ (by omega),
    by rw [hd, hb]⟩

end


/-! ## A pair of slots -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {sl : BitVec 64} {T : Nat} {d : DataMem}

/-- A slot's limb `j`, as a pair's walk reads it from the pair's base `b`, slot `i < 2` of it. -/
theorem pair_limb (g : CGeo m0 sl T d) {jj i : Nat} (hjj : 256 * jj + 256 ≤ 128 * T) (hi : i < 2)
    {l : Nat} (hl : l < 3) :
    (slotVal d (sl + BitVec.ofNat 64 (128 * (2 * jj + i)))).extractLsb' (64 * l) 64 =
      if wordOf d (sl + BitVec.ofNat 64 (256 * jj + 128 * i)) 8 % 2 = 1 then
        BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (256 * jj + 128 * i + 8 + 8 * l)) 8) else 0 := by
  have he : 128 * (2 * jj + i) = 256 * jj + 128 * i := by ring
  have hm : Mapped d (sl + BitVec.ofNat 64 (256 * jj + 128 * i) + 8#64) 24 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, FillDbl.addr_ofNat_add]
    exact (g.sub (o := 256 * jj + 128 * i + 8) (n := 24) (by omega) (by decide)).1
  rw [he, slotVal_limb hm hl, FillDbl.addr_ofNat_add]
  simp only [Nat.add_assoc]

/-- **A pair folded in**: from the loop's body (directive 358) with the pair's tags in RDX and RSI
and their third limbs under their tags in RDI and R8, to the next pair, the last slot or the
frees. -/
theorem body_spec (hp : Placed code k) (g : CGeo m0 sl T d) {j : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 358)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hdf : st.data.df = false) (hmem : st.data.dmem = d) (hlt : 2 * j + 2 ≤ 2 * (T / 2))
    (hrcx : reg st.data .rcx = sl + BitVec.ofNat 64 (256 * j))
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (256 * j + 128 * 0)) 8))
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (256 * j + 128 * 1)) 8))
    (hrdi : reg st.data .rdi = (slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + 0)))).extractLsb' (64 * 2) 64)
    (hr8 : reg st.data .r8 = (slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + 1)))).extractLsb' (64 * 2) 64)
    (hrax : reg st.data .rax = BitVec.ofNat 64 (2 * (T / 2) - 2 * j))
    (hr9 : reg st.data .r9 = BitVec.ofNat 64 (128 * (T - 1))) (hr13 : reg st.data .r13 = sl)
    (hrbx : reg st.data .rbx = (accOf d sl (2 * j)).extractLsb' 128 64)
    (hz3 : Z3 (st.data.zmms.get512 .mm3) (accOf d sl (2 * j)))
    (hz0 : Zero512 (st.data.zmms.get512 .mm0)) (hz1 : Zero512 (st.data.zmms.get512 .mm1))
    {R : MachineState → Prop}
    (next : ∀ st', AtLoop k m0 sl T d (j + 1) st' → Eventually (step1 Host.exe) R st')
    (odd : ∀ st', AtOdd k m0 sl T d st' → Eventually (step1 Host.exe) R st')
    (fin : ∀ st', AtEnd k m0 sl T d st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hjj : 256 * j + 256 ≤ 128 * T := by omega
  have hT64 : 128 * T ≤ 2 ^ 64 := by have := g.snw; unfold NoWrap at this; omega
  set b := sl + BitVec.ofNat 64 (256 * j) with hb
  obtain ⟨hbm, hbnw, hap⟩ := g.sub (o := 256 * j) (n := 256) hjj (by decide)
  set env := Env.ofMachine st.data [(fb m0, 312), (b, 256)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨by rw [Env.ofMachine_mem0, hmem]; exact g.fm, g.fnw⟩,
    ⟨by rw [Env.ofMachine_mem0, hmem]; exact hbm, hbnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)).toWFRo
  have hm0 : Match env comb2bS st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m0, 312), (b, 256)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [frameBytes, 256]) (known := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp,
        by show reg st.data .rcx = b + BitVec.ofInt 64 0; rw [hrcx, Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial).withVregs ⟨vecOk_zero hz0, vecOk_zero hz1, vecOk_z3 hz3, trivial⟩
  have hL : ∀ {o : Nat}, o + 8 ≤ 256 → env.load 1 o 8 = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) :=
    fun ho ↦ load_slot rfl (by rw [henv, Env.ofMachine_mem0, hmem]) hbm ho
  obtain ⟨S1, hS1⟩ := Option.isSome_iff_exists.mp cmpgtSome.1
  obtain ⟨S2, hS2⟩ := Option.isSome_iff_exists.mp cmpgtSome.2.1
  refine walk_then hp wBody hwf (by simp [AllOf, Stop.RetOk]) hpc hm0 ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h1
  refine cmpgtAt_ok hp hS1 hwf hpc1 hm1 fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match env ((cmpgtAt code 363 wBody.S0).getD wBody.S0) st2.data := by rw [hS1]; exact hm2
  refine walk_then hp wBody2 hwf (by simp [AllOf, Stop.RetOk]) hpc2 hm2' ⟨fun st3 h3 ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := h3
  refine cmpgtAt_ok hp hS2 hwf hpc3 hm3 fun st4 hm4 hpc4 ↦ ?_
  have hm4' : Match env ((cmpgtAt code 370 wBody2.S0).getD wBody2.S0) st4.data := by rw [hS2]; exact hm4
  -- The values after the pair.
  have hE : 2 ≤ 2 * (T / 2) - 2 * j := by omega
  have hacc : accOf d sl (2 * (j + 1)) = accOf d sl (2 * j) ^^^
      slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + 0))) ^^^
      slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + 1))) := by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, accOf_succ, accOf_succ]
    simp only [Nat.add_zero]
  have hlimb : ∀ {i l : Nat}, i < 2 → l < 3 → (slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + i)))).extractLsb' (64 * l) 64 =
      if wordOf d (sl + BitVec.ofNat 64 (256 * j + 128 * i)) 8 % 2 = 1 then
        BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (256 * j + 128 * i + 8 + 8 * l)) 8) else 0 :=
    fun hi hl ↦ pair_limb g hjj hi hl
  have hreg : ∀ {r : Reg64}, (Sym.reg r).eval env = reg st.data r := fun {r} ↦ rfl
  have hlane : ∀ {l : Nat}, l < 2 → ∀ {o0 o1 : Nat}, o0 = 8 + 8 * l → o1 = 128 + 8 + 8 * l →
      (laneS (.reg .rsi) (.load 1 o1 8) (laneS (.reg .rdx) (.load 1 o0 8) (.vreg .mm3 l))).eval env =
        (accOf d sl (2 * (j + 1))).extractLsb' (64 * l) 64 := by
    intro l hl o0 o1 h0 h1
    subst h0 h1
    rw [laneS_eval, laneS_eval, hreg, hreg, hrsi, hrdx, toNat_wordOf8, toNat_wordOf8,
      show (Sym.load 1 (128 + 8 + 8 * l) 8).eval env = env.load 1 (128 + 8 + 8 * l) 8 from rfl,
      show (Sym.load 1 (8 + 8 * l) 8).eval env = env.load 1 (8 + 8 * l) 8 from rfl,
      hL (by omega), hL (by omega),
      show (Sym.vreg .mm3 l).eval env = lane64 (st.data.zmms.get512 .mm3) l from rfl, hz3 l (by omega),
      hacc, xor_limb, xor_limb, hlimb (i := 0) (by decide) (by omega), hlimb (i := 1) (by decide) (by omega),
      FillDbl.addr_ofNat_add, FillDbl.addr_ofNat_add]
    have e0 : 256 * j + 128 * 0 + 8 + 8 * l = 256 * j + (8 + 8 * l) := by ring
    have e1 : 256 * j + 128 * 1 + 8 + 8 * l = 256 * j + (128 + 8 + 8 * l) := by ring
    have e2 : 256 * j + 128 * 0 = 256 * j := by ring
    rw [e0, e1, e2]
    rcases l with _ | _ | l
    · simp only [lanes2, List.getD_cons_zero]; ac_rfl
    · simp only [lanes2, List.getD_cons_succ, List.getD_cons_zero]; ac_rfl
    · omega
  have out : ∀ S' ∈ [wBody3.S0, wBody3.S1], ∀ st5 : MachineState, Match env S' st5.data →
      st5.data.dmem = d ∧ rspOf st5.data = fb m0 + 8#64 ∧ st5.data.df = false ∧
      reg st5.data .rax = BitVec.ofNat 64 (2 * (T / 2) - 2 * j - 2) ∧
      reg st5.data .rcx = sl + BitVec.ofNat 64 (256 * (j + 1)) ∧
      reg st5.data .rdx = sl + BitVec.ofNat 64 (256 * (j + 1)) ∧
      reg st5.data .r9 = BitVec.ofNat 64 (128 * (T - 1)) ∧ reg st5.data .r13 = sl ∧
      reg st5.data .rbx = (accOf d sl (2 * (j + 1))).extractLsb' 128 64 ∧
      Z3 (st5.data.zmms.get512 .mm3) (accOf d sl (2 * (j + 1))) ∧
      Zero512 (st5.data.zmms.get512 .mm0) ∧ Zero512 (st5.data.zmms.get512 .mm1) := by
    intro S' hS' st5 hm5
    obtain ⟨hax, hbx, hcx, hdx, hsp, hmem5, hv0, hv1, hv3, hkeep⟩ := bodyFacts S' hS'
    have hkr : ∀ r ∈ [Reg64.r9, .r13], reg st5.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep hr
    have hb256 : b + BitVec.ofNat 64 256 = sl + BitVec.ofNat 64 (256 * (j + 1)) := by
      rw [hb, FillDbl.addr_ofNat_add]; congr 2
    refine ⟨?_, ?_, hm5.df.trans hdf, ?_, ?_, ?_, (hkr _ (by simp)).trans hr9, (hkr _ (by simp)).trans hr13,
      ?_, ?_, zero_of_vecOk (hm5.vregs _ _ hv0), zero_of_vecOk (hm5.vregs _ _ hv1)⟩
    · refine FillTab.dmem_ext fun q ↦ ?_
      rw [hm5.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem5] at hw; cases hw]
      rw [henv, Env.ofMachine_mem0, hmem]
    · show st5.data.regs.get64 .rsp = _
      rw [hm5.regs _ _ hsp]
      rfl
    · show st5.data.regs.get64 .rax = _
      rw [hm5.regs _ _ hax]
      show BinOp.apply .add .W64 _ (reg st.data .rax) = _
      rw [hrax]
      exact sub2_apply hE (by omega)
    · show st5.data.regs.get64 .rcx = _
      rw [hm5.regs _ _ hcx]
      exact hb256
    · show st5.data.regs.get64 .rdx = _
      rw [hm5.regs _ _ hdx]
      exact hb256
    · show st5.data.regs.get64 .rbx = _
      rw [hm5.regs _ _ hbx]
      show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (reg st.data .rbx) (reg st.data .rdi))
        (reg st.data .r8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hrbx, hrdi, hr8, hacc, xor_limb, xor_limb]
    · exact z3_of_vecOk (hm5.vregs _ _ hv3) (hlane (l := 0) (by decide) rfl rfl)
        (hlane (l := 1) (by decide) rfl rfl)
  have hr9e : (reg st.data .r9) = BitVec.ofNat 64 (128 * (T - 1)) := hr9
  refine walk_then hp wBody3 hwf (by simp [AllOf, Stop.RetOk]) hpc4 hm4'
    ⟨fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, fun st5 h5 ↦ ?_, trivial⟩
  · -- The last pair, `T` odd: the last slot.
    obtain ⟨hm5, ⟨hc1, hc2, -⟩, hpc5⟩ := h5
    change (!(low .W8 (BinOp.apply .and .W8 (reg st.data .r9) (reg st.data .r9))).msb) = true at hc1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614)
      (reg st.data .rax)) (BitVec.ofNat 64 0) = true at hc2
    rw [hr9e, msb8_r9] at hc1
    rw [hrax, sub2_eq0 (by omega)] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hc1 hc2
    obtain ⟨hd5, hsp5, hdf5, -, -, hdx5, -, h135, hbx5, hz35, hz05, -⟩ := out _ (by simp) st5 hm5
    have hTj : 2 * (j + 1) = T - 1 := by omega
    exact odd st5 { pc := hpc5, rsp := hsp5, df := hdf5, mem := hd5
                    rdx := by rw [hdx5]; congr 2; omega
                    r13 := h135, rbx := by rw [hbx5, hTj], z3 := by rw [← hTj]; exact hz35
                    z0 := hz05, odd := by omega }
  · -- The last pair, `T` even: the frees.
    obtain ⟨hm5, ⟨hc1, hc2, -⟩, hpc5⟩ := h5
    change (!(low .W8 (BinOp.apply .and .W8 (reg st.data .r9) (reg st.data .r9))).msb) = false at hc1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614)
      (reg st.data .rax)) (BitVec.ofNat 64 0) = true at hc2
    rw [hr9e, msb8_r9] at hc1
    rw [hrax, sub2_eq0 (by omega)] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1 hc2
    obtain ⟨hd5, hsp5, hdf5, -, -, -, -, h135, hbx5, hz35, -, -⟩ := out _ (by simp) st5 hm5
    have hTj : 2 * (j + 1) = T := by omega
    exact fin st5 { pc := hpc5, rsp := hsp5, df := hdf5, mem := hd5, r13 := h135
                    rbx := by rw [hbx5, hTj], z3 := by rw [← hTj]; exact hz35 }
  · -- Another pair.
    obtain ⟨hm5, ⟨hc2, -⟩, hpc5⟩ := h5
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614)
      (reg st.data .rax)) (BitVec.ofNat 64 0) = false at hc2
    rw [hrax, sub2_eq0 (by omega)] at hc2
    simp only [decide_eq_false_iff_not] at hc2
    obtain ⟨hd5, hsp5, hdf5, hax5, hcx5, -, h95, h135, hbx5, hz35, hz05, hz15⟩ := out _ (by simp) st5 hm5
    exact next st5 { pc := hpc5, rsp := hsp5, df := hdf5, mem := hd5, rcx := hcx5
                     rax := by rw [hax5, show 2 * (T / 2) - 2 * j - 2 = 2 * (T / 2) - 2 * (j + 1) by omega]
                     r9 := h95, r13 := h135, rbx := hbx5, z3 := hz35, z0 := hz05, z1 := hz15
                     lt := by omega }

end


/-! ## The loop and the last slot -/

public section

variable [Host] {k : Nat} {m0 : MachineData} {sl : BitVec 64} {T : Nat} {d : DataMem}

omit [Host] in
/-- A tag's test, as the pair's walk makes it. -/
theorem tag_cond {x : Nat} (hx : x < 2 ^ 64) {c : Bool}
    (h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = c) : c = decide (x % 2 = 0) := by
  rw [eq8_and1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at h
  exact h.symm

omit [Host] in
/-- The third limb a pair's walk reads under a tag `c`. -/
theorem third_eval [Kraken.Labels] {env : Env} {x o : Nat} {c : Bool} (hc : c = decide (x % 2 = 0))
    {w : BitVec 64} (hw : (Sym.load 1 o 8).eval env = w) :
    (if c then Sym.lit 0 else Sym.load 1 o 8).eval env = if x % 2 = 1 then w else 0 := by
  subst hc
  by_cases h0 : x % 2 = 0
  · simp only [decide_eq_true h0, ite_true, show ¬ (x % 2 = 1) by omega, ite_false]; rfl
  · rw [decide_eq_false h0]
    simp only [Bool.false_eq_true, ite_false, show x % 2 = 1 by omega, ite_true]
    exact hw

/-- **The loop's head**: a pair's tags and their third limbs, to the body. -/
theorem loop_step (hp : Placed code k) (g : CGeo m0 sl T d) {j : Nat} {st : MachineState}
    (h : AtLoop k m0 sl T d j st) {R : MachineState → Prop}
    (next : ∀ st', AtLoop k m0 sl T d (j + 1) st' → Eventually (step1 Host.exe) R st')
    (odd : ∀ st', AtOdd k m0 sl T d st' → Eventually (step1 Host.exe) R st')
    (fin : ∀ st', AtEnd k m0 sl T d st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hjj : 256 * j + 256 ≤ 128 * T := by have := h.lt; omega
  set b := sl + BitVec.ofNat 64 (256 * j) with hb
  obtain ⟨hbm, hbnw, hap⟩ := g.sub (o := 256 * j) (n := 256) hjj (by decide)
  have hmem := h.mem
  set env := Env.ofMachine st.data [(fb m0, 312), (b, 256)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨by rw [Env.ofMachine_mem0, hmem]; exact g.fm, g.fnw⟩,
    ⟨by rw [Env.ofMachine_mem0, hmem]; exact hbm, hbnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)).toWFRo
  have hm0 : Match env comb2S st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m0, 312), (b, 256)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [frameBytes, 256]) (known := [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp,
        by show reg st.data .rcx = b + BitVec.ofInt 64 0; rw [h.rcx, Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial).withVregs ⟨vecOk_zero h.z0, vecOk_zero h.z1, vecOk_z3 h.z3, trivial⟩
  have hL : ∀ {o : Nat}, o + 8 ≤ 256 → env.load 1 o 8 = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) :=
    fun ho ↦ load_slot rfl (by rw [henv, Env.ofMachine_mem0, hmem]) hbm ho
  have hw : ∀ o, wordOf d (b + BitVec.ofNat 64 o) 8 < 2 ^ 64 := fun o ↦ by
    have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d (b + BitVec.ofNat 64 o) 8
    norm_num at this ⊢; omega
  have hb0 : b + BitVec.ofNat 64 0 = sl + BitVec.ofNat 64 (256 * j + 128 * 0) := by
    rw [hb, FillDbl.addr_ofNat_add]
  have hb128 : b + BitVec.ofNat 64 128 = sl + BitVec.ofNat 64 (256 * j + 128 * 1) := by
    rw [hb, FillDbl.addr_ofNat_add]
  have hthird : ∀ {i : Nat}, i < 2 → ∀ {c : Bool}, c = decide (wordOf d (b + BitVec.ofNat 64 (128 * i)) 8 % 2 = 0) →
      (if c then Sym.lit 0 else Sym.load 1 (128 * i + 24) 8).eval env =
        (slotVal d (sl + BitVec.ofNat 64 (128 * (2 * j + i)))).extractLsb' (64 * 2) 64 := by
    intro i hi c hc
    rw [pair_limb g hjj hi (by decide), show sl + BitVec.ofNat 64 (256 * j + 128 * i) =
      b + BitVec.ofNat 64 (128 * i) by rw [hb, FillDbl.addr_ofNat_add]]
    refine third_eval hc ?_
    show env.load 1 (128 * i + 24) 8 = _
    rw [hL (by omega), hb, FillDbl.addr_ofNat_add]
    congr 4
  have hrsp' : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.reg .rsp = some (.ptr 0 8) →
      rspOf m = fb m0 + 8#64 := fun {S' m} hm hs ↦ by
    show m.regs.get64 .rsp = _
    rw [hm.regs _ _ hs]
    rfl
  have hreg1 : ∀ {S' : SState} {m : MachineData} {r : Reg64} {o : Nat}, Match env S' m →
      S'.reg r = some (.load 1 o 8) → o + 8 ≤ 256 →
      reg m r = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) := fun {S' m r o} hm hs ho ↦ by
    show m.regs.get64 r = _
    rw [hm.regs _ _ hs]
    exact hL ho
  have leaf : ∀ S' ∈ [wComb2.S0, wComb2.S1, wComb2.S2, wComb2.S3], ∀ (c0 c1 : Bool),
      S'.reg .rdi = some (if c0 then .lit 0 else .load 1 (128 * 0 + 24) 8) →
      S'.reg .r8 = some (if c1 then .lit 0 else .load 1 (128 * 1 + 24) 8) →
      ∀ st1 : MachineState, Match env S' st1.data →
      c0 = decide (wordOf d (b + BitVec.ofNat 64 (128 * 0)) 8 % 2 = 0) →
      c1 = decide (wordOf d (b + BitVec.ofNat 64 (128 * 1)) 8 % 2 = 0) →
      st1.pc = Host.addrOf (k + 358) → Eventually (step1 Host.exe) R st1 := by
    intro S' hS' c0 c1 hdi h8 st1 hm1 hc0 hc1 hpc1
    obtain ⟨hcx, hdx, hsi, hsp, hmem1, hz0, hz1, hz3, hkeep⟩ := comb2Facts S' hS'
    have hkr : ∀ r ∈ [Reg64.rax, .rbx, .r9, .r13], reg st1.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr
    have hd1 : st1.data.dmem = d := by
      refine FillTab.dmem_ext fun q ↦ ?_
      rw [hm1.get?_mem0_ro hwf fun ⟨w, hw', _⟩ ↦ by rw [hmem1] at hw'; cases hw']
      rw [henv, Env.ofMachine_mem0, hmem]
    have hrcx1 : reg st1.data .rcx = sl + BitVec.ofNat 64 (256 * j) := by
      show st1.data.regs.get64 .rcx = _
      rw [hm1.regs _ _ hcx]
      show b + BitVec.ofInt 64 0 = _
      rw [Trace.add_ofInt_zero]
    have hrdx1 := hreg1 hm1 hdx (by decide)
    have hrsi1 := hreg1 hm1 hsi (by decide)
    rw [hb0] at hrdx1
    rw [hb128] at hrsi1
    have hrdi1 : reg st1.data .rdi = _ := (hm1.regs _ _ hdi).trans (hthird (i := 0) (by decide) hc0)
    have hr81 : reg st1.data .r8 = _ := (hm1.regs _ _ h8).trans (hthird (i := 1) (by decide) hc1)
    exact body_spec hp g hpc1 (hrsp' hm1 hsp) (hm1.df.trans h.df) hd1 h.lt hrcx1 hrdx1 hrsi1 hrdi1 hr81
      ((hkr .rax (by simp)).trans h.rax) ((hkr .r9 (by simp)).trans h.r9) ((hkr .r13 (by simp)).trans h.r13)
      ((hkr .rbx (by simp)).trans h.rbx) (z3_keep (hm1.vregs _ _ hz3) h.z3) (zero_of_vecOk (hm1.vregs _ _ hz0))
      (zero_of_vecOk (hm1.vregs _ _ hz1)) next odd fin
  have hcond : ∀ {o : Nat} {c : Bool}, o + 8 ≤ 256 →
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 1 o 8) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = c →
      c = decide (wordOf d (b + BitVec.ofNat 64 o) 8 % 2 = 0) := fun ho hc ↦ by
    rw [hL ho] at hc
    exact tag_cond (hw _) hc
  obtain ⟨t00, t01, t10, t11, t20, t21, t30, t31⟩ := comb2Thirds
  refine walk_then hp wComb2 hwf (by simp [AllOf, Stop.RetOk]) h.pc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · obtain ⟨hm1, ⟨hc1, hc0, -⟩, hpc1⟩ := h1
    exact leaf _ (by simp) true true t00 t01 st1 hm1 (hcond (by decide) hc0) (hcond (by decide) hc1) hpc1
  · obtain ⟨hm1, ⟨hc1, hc0, -⟩, hpc1⟩ := h1
    exact leaf _ (by simp) true false t10 t11 st1 hm1 (hcond (by decide) hc0) (hcond (by decide) hc1) hpc1
  · obtain ⟨hm1, ⟨hc1, hc0, -⟩, hpc1⟩ := h1
    exact leaf _ (by simp) false true t20 t21 st1 hm1 (hcond (by decide) hc0) (hcond (by decide) hc1) hpc1
  · obtain ⟨hm1, ⟨hc1, hc0, -⟩, hpc1⟩ := h1
    exact leaf _ (by simp) false false t30 t31 st1 hm1 (hcond (by decide) hc0) (hcond (by decide) hc1) hpc1

end


public section

variable [Host] {k : Nat} {m0 : MachineData} {sl : BitVec 64} {T : Nat} {d : DataMem}

/-- **The last slot**, `T` odd: folded in, to the frees. -/
theorem odd_spec (hp : Placed code k) (g : CGeo m0 sl T d) {st : MachineState}
    (h : AtOdd k m0 sl T d st) {R : MachineState → Prop}
    (fin : ∀ st', AtEnd k m0 sl T d st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT1 := g.T1
  set b := sl + BitVec.ofNat 64 (128 * (T - 1)) with hb
  obtain ⟨hbm, hbnw, hap⟩ := g.sub (o := 128 * (T - 1)) (n := 128) (by omega) (by decide)
  have hmem := h.mem
  set env := Env.ofMachine st.data [(fb m0, 312), (b, 128)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨by rw [Env.ofMachine_mem0, hmem]; exact g.fm, g.fnw⟩,
    ⟨by rw [Env.ofMachine_mem0, hmem]; exact hbm, hbnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)).toWFRo
  have hm0 : Match env comb1S st.data :=
    (match_ofMachine (m := st.data) (regions := [(fb m0, 312), (b, 128)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [frameBytes, 128]) (known := [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp,
        by show reg st.data .rdx = b + BitVec.ofInt 64 0; rw [h.rdx, Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial).withVregs ⟨vecOk_zero h.z0, vecOk_z3 h.z3, trivial⟩
  have hL : ∀ {o : Nat}, o + 8 ≤ 128 → env.load 1 o 8 = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) :=
    fun ho ↦ Trace.eval_load ⟨by
      rw [henv, Env.ofMachine_mem0, hmem]
      exact fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact hbm _ (by omega), by
      rw [henv, Env.ofMachine_mem0, hmem]; rfl⟩
  have hw : wordOf d b 8 < 2 ^ 64 := by
    have := ProverX64V3Clmul.Pool.GPowers.wordOf_lt d b 8
    norm_num at this ⊢; omega
  have hb0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero _
  have hacc : accOf d sl T = accOf d sl (T - 1) ^^^ slotVal d b := by
    rw [hb, ← accOf_succ, Nat.sub_add_cancel hT1]
  have hlimb : ∀ {l : Nat}, l < 3 → (slotVal d b).extractLsb' (64 * l) 64 =
      if wordOf d b 8 % 2 = 1 then BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 (8 + 8 * l)) 8) else 0 :=
    fun hl ↦ slotVal_limb (by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      exact fun i hi ↦ by rw [FillDbl.addr_ofNat_add]; exact hbm _ (by omega)) hl
  obtain ⟨S1, hS1⟩ := Option.isSome_iff_exists.mp cmpgtSome.2.2
  refine walk_then hp wComb1 hwf ⟨trivial, trivial⟩ h.pc hm0 ⟨fun st1 h1 ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h1
  refine cmpgtAt_ok hp hS1 hwf hpc1 hm1 fun st2 hm2 hpc2 ↦ ?_
  have hm2' : Match env ((cmpgtAt code 436 wComb1.S0).getD wComb1.S0) st2.data := by rw [hS1]; exact hm2
  have hlane : ∀ {l : Nat}, l < 2 → ∀ {o : Nat}, o = 8 + 8 * l →
      (laneS (.load 1 0 8) (.load 1 o 8) (.vreg .mm3 l)).eval env = (accOf d sl T).extractLsb' (64 * l) 64 := by
    intro l hl o ho
    subst ho
    rw [laneS_eval, show (Sym.load 1 0 8).eval env = env.load 1 0 8 from rfl,
      show (Sym.load 1 (8 + 8 * l) 8).eval env = env.load 1 (8 + 8 * l) 8 from rfl, hL (by decide),
      hL (by omega), hb0, toNat_wordOf8,
      show (Sym.vreg .mm3 l).eval env = lane64 (st.data.zmms.get512 .mm3) l from rfl, h.z3 l (by omega),
      hacc, xor_limb, hlimb (by omega)]
    rcases l with _ | _ | l
    · simp only [lanes2, List.getD_cons_zero]
      split <;> simp [BitVec.xor_comm]
    · simp only [lanes2, List.getD_cons_succ, List.getD_cons_zero]
      split <;> simp [BitVec.xor_comm]
    · omega
  have out : ∀ S' ∈ [wComb1b.S0, wComb1b.S1], ∀ st3 : MachineState, Match env S' st3.data →
      st3.data.dmem = d ∧ rspOf st3.data = fb m0 + 8#64 ∧ st3.data.df = false ∧
      reg st3.data .r13 = sl ∧ Z3 (st3.data.zmms.get512 .mm3) (accOf d sl T) := by
    intro S' hS' st3 hm3
    obtain ⟨hsp, hmem3, hv3, hkeep⟩ := comb1Facts S' hS'
    refine ⟨?_, ?_, hm3.df.trans h.df, (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep (by simp)).trans h.r13,
      z3_of_vecOk (hm3.vregs _ _ hv3) (hlane (l := 0) (by decide) rfl) (hlane (l := 1) (by decide) rfl)⟩
    · refine FillTab.dmem_ext fun q ↦ ?_
      rw [hm3.get?_mem0_ro hwf fun ⟨w, hw', _⟩ ↦ by rw [hmem3] at hw'; cases hw']
      rw [henv, Env.ofMachine_mem0, hmem]
    · show st3.data.regs.get64 .rsp = _
      rw [hm3.regs _ _ hsp]
      rfl
  have htag : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 1 0 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide (wordOf d b 8 % 2 = 0) := by
    rw [hL (by decide), hb0, eq8_and1, toNat_wordOf8]
  have hthird := hlimb (l := 2) (by decide)
  obtain ⟨r0, r1⟩ := comb1Thirds
  refine walk_then hp wComb1b hwf (by simp [AllOf, Stop.RetOk]) hpc2 hm2'
    ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
  · obtain ⟨hm3, ⟨hc, -⟩, hpc3⟩ := h3
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 1 0 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = true at hc
    rw [htag, decide_eq_true_iff] at hc
    obtain ⟨hd3, hsp3, hdf3, h133, hz33⟩ := out _ (by simp) st3 hm3
    refine fin st3 { pc := hpc3, rsp := hsp3, df := hdf3, mem := hd3, r13 := h133, z3 := hz33, rbx := ?_ }
    show st3.data.regs.get64 .rbx = _
    rw [hm3.regs _ _ r0, hacc, xor_limb, show (128 : Nat) = 64 * 2 from rfl, hthird,
      ite_eq_right (by omega)]
    rw [show ∀ x : BitVec 64, x ^^^ 0 = x from fun _ ↦ BitVec.xor_zero]
    exact h.rbx
  · obtain ⟨hm3, ⟨hc, -⟩, hpc3⟩ := h3
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 1 0 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = false at hc
    rw [htag, decide_eq_false_iff_not] at hc
    obtain ⟨hd3, hsp3, hdf3, h133, hz33⟩ := out _ (by simp) st3 hm3
    refine fin st3 { pc := hpc3, rsp := hsp3, df := hdf3, mem := hd3, r13 := h133, z3 := hz33, rbx := ?_ }
    show st3.data.regs.get64 .rbx = _
    rw [hm3.regs _ _ r1, hacc, xor_limb, show (128 : Nat) = 64 * 2 from rfl, hthird,
      ite_eq_left (by omega)]
    show BinOp.apply .xor .W64 (reg st.data .rbx) (env.load 1 24 8) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h.rbx, hL (by decide)]

/-- **The loop**, from the pair `j`: to the frees, through the last slot when `T` is odd. -/
theorem loop_spec (hp : Placed code k) (g : CGeo m0 sl T d) {R : MachineState → Prop}
    (fin : ∀ st', AtEnd k m0 sl T d st' → Eventually (step1 Host.exe) R st') :
    ∀ n j st, T / 2 = j + 1 + n → AtLoop k m0 sl T d j st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro j st hn h
    exact loop_step hp g h (fun st' h' ↦ absurd h'.lt (by omega)) (fun st' h' ↦ odd_spec hp g h' fin) fin
  | succ n ih =>
    intro j st hn h
    exact loop_step hp g h (fun st' h' ↦ ih (j + 1) st' (by omega) h') (fun st' h' ↦ odd_spec hp g h' fin) fin

end


/-! ## From the dispatch's end -/

public section

theorem and_even {x : Nat} (hx : x < 2 ^ 64) : x &&& 18446744073709551614 = 2 * (x / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709551614 : Nat) = 2 * (2 ^ 63 - 1) by norm_num]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 63
    · simp [hi]
    · simp only [hi, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : x / 2 < 2 ^ 63)
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- `128 (T - 1)`, as the code computes it from `128 T`. -/
theorem sub128_apply {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 57) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (BitVec.ofNat 64 (128 * T)) =
      BitVec.ofNat 64 (128 * (T - 1)) := by
  rw [Trace.add_ofNat_apply]
  exact BitVec.eq_of_toNat_eq (by simp; omega)

theorem shr7_apply {x : Nat} (hx : x < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (x / 128) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  refine (BitVec.toNat_ushiftRight _ 7).trans ?_
  rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : x / 128 < 2 ^ 64)]

/-- The pairs' slots, `T` rounded down to even, as the code computes it. -/
theorem pairs_apply {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 57) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 18446744073709551488) (BitVec.ofNat 64 (128 * T))) (BitVec.ofNat 64 7))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551614) = BitVec.ofNat 64 (2 * (T / 2)) := by
  rw [sub128_apply h1 hT, shr7_apply (by omega), Trace.add_ofNat_apply,
    show 128 * (T - 1) / 128 + 1 = T by omega]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : T < 2 ^ 64), Nat.mod_eq_of_lt (by decide : (18446744073709551614 : Nat) < 2 ^ 64),
    and_even (by omega), Nat.mod_eq_of_lt (by omega : 2 * (T / 2) < 2 ^ 64)]

theorem accOf_congr {d d' : DataMem} {sl : BitVec 64} {T : Nat}
    (h : ∀ w < T, ∀ i < 32, d'.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i) =
      d.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i)) :
    accOf d' sl T = accOf d sl T := by
  simp only [accOf]
  congr 1
  refine List.map_congr_left fun w hw ↦ ?_
  rw [List.mem_range] at hw
  exact slotVal_congr fun i hi ↦ h w hw i hi

theorem CGeo.of_agree [Kraken.Labels] {m0 : MachineData} {sl : BitVec 64} {T : Nat} {d d' : DataMem}
    (g : CGeo m0 sl T d) (hk : Kept d d') : CGeo m0 sl T d' :=
  ⟨fun i hi ↦ hk _ (g.fm i hi), g.fnw, fun i hi ↦ hk _ (g.sm i hi), g.snw, g.ap, g.T1⟩

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {sl : BitVec 64} {T : Nat}

/-- **The combine**: from the dispatch's end (directive 340), `IN_TASK` cleared, the slots folded
into XMM3 and RBX in worker order, to the frees (`AtEnd`), memory as before but `IN_TASK` `0`. -/
theorem comb_spec (hp : Placed code k) {it : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 340)) (hrsp : rspOf st.data = fb m0 + 8#64)
    (hdf : st.data.df = false) (hr14 : reg st.data .r14 = it) (hrbx : reg st.data .rbx = BitVec.ofNat 64 T)
    (hr13 : reg st.data .r13 = sl) (g : CGeo m0 sl T st.data.dmem) (hT : T < 2 ^ 57)
    (hitm : (st.data.dmem.get? it).isSome) (hitF : Apart (fb m0) 312 it 1)
    (hitS : ∀ q, InRange sl (128 * T) q → q ≠ it)
    (h96 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 96) 8 (128 * T)) {R : MachineState → Prop}
    (cont : ∀ st', AtEnd k m0 sl T st'.data.dmem st' →
      (∀ q, q ≠ it → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? it = some 0 →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT1 := g.T1
  set env := Env.ofMachine st.data [(fb m0, 312), (it, 1)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨g.fm, g.fnw⟩,
    ⟨fun i hi ↦ by obtain rfl : i = 0 := by omega
                   rw [BitVec.add_zero]; exact hitm, by unfold NoWrap; have := it.isLt; omega⟩, trivial⟩
    (List.pairwise_pair.mpr hitF)).toWFRo
  have hm0 : Match env doneS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp,
        by show reg st.data .r14 = it + BitVec.ofInt 64 0; rw [hr14, Trace.add_ofInt_zero], trivial⟩
      trivial trivial trivial
  have hL96 : env.load 0 96 8 = BitVec.ofNat 64 (128 * T) := Trace.eval_load h96
  -- After the walk: `IN_TASK` cleared, the rest as before.
  have hmemOut : ∀ S' ∈ [wDone.S1, wDone.S2], S'.mem = [⟨1, 0, 1, .lit 0⟩] → ∀ st1 : MachineState,
      Match env S' st1.data → (∀ q, q ≠ it → st1.data.dmem.get? q = st.data.dmem.get? q) ∧
        st1.data.dmem.get? it = some 0 := by
    intro S' _ hmem st1 hm1
    refine ⟨fun q hq ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_, ?_⟩
    · rw [hmem] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := it.isLt
      simp at h1 h2
      exact hq (BitVec.eq_of_toNat_eq (by omega))
    · have := hm1.mem 1 it 1 rfl 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this, memByte, hmem]
      simp [findWrite, Sym.byteOf, Sym.eval]
  have hslots : ∀ {d' : DataMem}, (∀ q, q ≠ it → d'.get? q = st.data.dmem.get? q) →
      ∀ w < T, ∀ i < 32, d'.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (sl + BitVec.ofNat 64 (128 * w) + BitVec.ofNat 64 i) := by
    intro d' hag w hw i hi
    refine hag _ fun he ↦ hitS _ ?_ he
    rw [FillDbl.addr_ofNat_add]
    exact FillTab.inRange_add_of_lt (by omega)
  have hnw := g.snw
  unfold NoWrap at hnw
  have fin : ∀ st', (∀ q, q ≠ it → st'.data.dmem.get? q = st.data.dmem.get? q) →
      st'.data.dmem.get? it = some 0 → AtEnd k m0 sl T st'.data.dmem st' →
      Eventually (step1 Host.exe) R st' := fun st' hag hit he ↦ cont st' he hag hit
  have hS : ∀ S' ∈ [wDone.S1, wDone.S2], S'.mem = [⟨1, 0, 1, .lit 0⟩] → ∀ st1 : MachineState,
      Match env S' st1.data → CGeo m0 sl T st1.data.dmem ∧ (∀ q, q ≠ it → st1.data.dmem.get? q = st.data.dmem.get? q) ∧
        st1.data.dmem.get? it = some 0 := fun S' hS' hmem st1 hm1 ↦ by
    obtain ⟨hag, hit⟩ := hmemOut S' hS' hmem st1 hm1
    exact ⟨g.of_agree (hm1.kept_ro hwf), hag, hit⟩
  -- Every path from the end keeps memory and `IN_TASK`: the end's continuation.
  have keep : ∀ {st1 : MachineState}, CGeo m0 sl T st1.data.dmem →
      (∀ q, q ≠ it → st1.data.dmem.get? q = st.data.dmem.get? q) → st1.data.dmem.get? it = some 0 →
      ∀ st', AtEnd k m0 sl T st1.data.dmem st' → Eventually (step1 Host.exe) R st' := by
    intro st1 _ hag hit st' he
    have hd := he.mem
    exact fin st' (fun q hq ↦ by rw [hd]; exact hag q hq) (by rw [hd]; exact hit) (by rw [hd]; exact he)
  have hrbxT : reg st.data .rbx = BitVec.ofNat 64 T := hrbx
  refine walk_then hp wDone hwf (by simp [AllOf, Stop.RetOk]) hpc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `T = 0`: there is a slot.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rbx) (reg st.data .rbx))
      (BitVec.ofNat 64 0) = true at hc
    rw [FillTab.and64_self_apply, hrbxT, Trace.eq_apply (by omega) (by decide)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  · -- `T = 1`: the last slot alone.
    obtain ⟨hm1, ⟨hc, -⟩, hpc1⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488)
      (env.load 0 96 8)) (BitVec.ofNat 64 0) = true at hc
    rw [hL96, sub128_apply hT1 hT, Trace.eq_apply (by omega) (by decide)] at hc
    have hT1' : T = 1 := by have := of_decide_eq_true hc; omega
    obtain ⟨hbx, hdx, hsp, hmem, hv3, hv0, hkeep⟩ := done1Facts
    obtain ⟨g1, hag, hit⟩ := hS _ (by simp) hmem st1 hm1
    refine odd_spec hp g1 (st := st1) ?_ (keep g1 hag hit)
    have h13 : reg st1.data .r13 = sl := (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep (by simp)).trans hr13
    exact { pc := hpc1, df := hm1.df.trans hdf, mem := rfl, r13 := h13, odd := by omega
            rsp := by show st1.data.regs.get64 .rsp = _; rw [hm1.regs _ _ hsp]; rfl
            rdx := by
              show st1.data.regs.get64 .rdx = _
              rw [hm1.regs _ _ hdx, hT1']
              show reg st.data .r13 = _
              rw [hr13]; exact (BitVec.add_zero _).symm
            rbx := by
              show st1.data.regs.get64 .rbx = _
              rw [hm1.regs _ _ hbx, hT1', accOf_zero]; rfl
            z3 := by
              rw [hT1', accOf_zero]
              intro j hj
              rw [hm1.vregs _ _ hv3 j hj]
              rcases j with _ | _ | j <;> rfl
            z0 := zero_of_vecOk (hm1.vregs _ _ hv0) }
  · -- `T ≥ 2`: the pairs.
    obtain ⟨hm1, ⟨hc, hc', -⟩, hpc1⟩ := h1
    change CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488)
      (env.load 0 96 8)) (BitVec.ofNat 64 0) = false at hc
    rw [hL96, sub128_apply hT1 hT, Trace.eq_apply (by omega) (by decide)] at hc
    have hT2 : 2 ≤ T := by have := of_decide_eq_false hc; omega
    obtain ⟨hax, h9, hbx, hcx, hsp, hmem, hv3, hv0, hv1, hkeep⟩ := done2Facts
    obtain ⟨g1, hag, hit⟩ := hS _ (by simp) hmem st1 hm1
    have h13 : reg st1.data .r13 = sl := (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep (by simp)).trans hr13
    refine loop_spec hp g1 (keep g1 hag hit) (T / 2 - 1) 0 st1 (by omega) ?_
    exact { pc := hpc1, df := hm1.df.trans hdf, mem := rfl, r13 := h13, lt := by omega
            rsp := by show st1.data.regs.get64 .rsp = _; rw [hm1.regs _ _ hsp]; rfl
            rcx := by
              show st1.data.regs.get64 .rcx = _
              rw [hm1.regs _ _ hcx]
              show reg st.data .r13 = _
              rw [hr13]; exact (BitVec.add_zero _).symm
            rax := by
              show st1.data.regs.get64 .rax = _
              rw [hm1.regs _ _ hax]
              show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64
                (BitVec.ofNat 64 18446744073709551488) (env.load 0 96 8)) (BitVec.ofNat 64 7))
                (BitVec.ofNat 64 1)) (BitVec.ofNat 64 18446744073709551614) = _
              rw [hL96, pairs_apply hT1 hT, Nat.mul_zero, Nat.sub_zero]
            r9 := by
              show st1.data.regs.get64 .r9 = _
              rw [hm1.regs _ _ h9]
              show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (env.load 0 96 8) = _
              rw [hL96, sub128_apply hT1 hT]
            rbx := by
              show st1.data.regs.get64 .rbx = _
              rw [hm1.regs _ _ hbx, accOf_zero]; rfl
            z3 := by
              rw [accOf_zero]
              intro j hj
              rw [hm1.vregs _ _ hv3 j hj]
              rcases j with _ | _ | j <;> rfl
            z0 := zero_of_vecOk (hm1.vregs _ _ hv0)
            z1 := zero_of_vecOk (hm1.vregs _ _ hv1) }

end

end ProverX64V3Clmul.Mle.EvalPar
