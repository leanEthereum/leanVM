module

public import ProverAsm.Bus.X64.FoldWindow.H8

/-!
# `fold_scalar`'s window: the next run

`n22_step`: with no front, from the position: no run left, the front the rows to the window's end,
not covered (`r18`); else the next run peeked into R9 (`pk`, its 16 bytes region 12). R15 says whether
the run was peeked before; else the runs' cursor R11 is read and moved on.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Coarsen (eq64 ult64 add64 and64 shl4)
open ProverAsm.Bus.X64.ProductsInto.Kernel (shr64)
open ProverX64V3Clmul.Bus.FoldScalarClosure2 (code)

set_option Elab.async false

@[expose] public section

/-- The ghosts at `pk`, R9 the peeked run (ghost 47) where the iterator holds it (ghost 39). -/
def pkG (g : Nat → BitVec 64) (i : Nat) : BitVec 64 := if i = 39 then g 47 else g i

/-- At the peeked run: no front, R13 the position, a row left, the run peeked. -/
def QP (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ k0 j, QH n id values r base m0 k0 j 2 (pkG g) d ∧ flag (g 34) = 2 ∧ g 35 = g 37 ∧ (g 48).toNat = 4 ∧
    (g 38).toNat = 1 ∧ g 47 ≠ 0#64

/-- The runs' end, the peek of the runs' cursor R11 (null at the end) and the cursor moved on, as the
code computes them. -/
def runsEndS : Sym := .bin .add .W64 (.var 112) (.bin .shl .W64 (.var 113) (.lit 4))
def peekS : Sym := .ite (.not (.cmp .eq .W64 (.var 40) runsEndS)) (.var 40) (.lit 0)
def nextS : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.var 40) runsEndS)) (.lit 1)
    (.lit 0))) (.lit 4)) (.var 40)

/-- Run `ν`'s address. -/
def runA (m0 : MachineData) (ν : Nat) : BitVec 64 := pA m0 + BitVec.ofNat 64 (16 * ν)

/-- The kinds of `pk`'s regions: `rs1`'s and a run. -/
def ksP : List Kd := ks1 ++ [.obj]

end

public section

theorem pk_kinds : kindsOk pk ksP 12 = true := by decide +kernel

section
variable [Host] {k S n : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat}
  {m0 : MachineData}

/-- The window's rows end below `2 ^ 64`. -/
theorem wend_lt (hI : Inp S identity values r base n m0) : base + n < 2 ^ 62 := by
  have := hI.rows; have := hI.size; omega

/-- **The window's end**, as the code computes it: `len / 4 + base`. -/
theorem endE_eval (hI : Inp S identity values r base n m0) {g : Nat → BitVec 64} (hf : Fixed m0 440 g) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 2) (BitVec.ofNat 64 2)) (g 4) = BitVec.ofNat 64 (base + n) := by
  have h2 : (g 2).toNat = 4 * n := by rw [show (2 : Nat) = Reg64.rcx.idx from rfl, hf.regs]; exact hI.cnt
  have h4 := g4_base hI hf
  have := wend_lt hI
  rw [add64, shr64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h2, h4, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The runs' end, as the code computes it. -/
theorem runsEnd_eval {g : Nat → BitVec 64} (hb : SrchB identity m0 g) :
    BinOp.apply .add .W64 (g 112) (BinOp.apply .shl .W64 (g 113) (BitVec.ofNat 64 4)) =
      pA m0 + BitVec.ofNat 64 (16 * identity.length) := by
  rw [add64, shl4, run_at, hb.1, hb.2]

/-- The runs' buffer is not null. -/
theorem pA_pos (hI : Inp S identity values r base n m0) : 0 < (pA m0).toNat := by
  obtain ⟨_, -, -, -, -, -, h0, -⟩ := hI.runsV
  rcases Nat.eq_zero_or_pos (pA m0).toNat with h | h
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
  · exact h

/-- Run `ν`'s address: the runs' end exactly at `ν = len`, and not null below it. -/
theorem run_addr (hI : Inp S identity values r base n m0) {ν : Nat} (hν : ν ≤ identity.length) :
    (pA m0 + BitVec.ofNat 64 (16 * ν) = pA m0 + BitVec.ofNat 64 (16 * identity.length) ↔ ν = identity.length) ∧
      (ν < identity.length → pA m0 + BitVec.ofNat 64 (16 * ν) ≠ 0#64) := by
  have hnw := runs_nw hI
  have hp := pA_pos hI
  refine ⟨⟨fun h => ?_, fun h => by rw [h]⟩, fun hl h => ?_⟩
  · have := congrArg BitVec.toNat ((BitVec.add_right_inj (pA m0)).mp h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    simp at this; omega

/-- The rows' `Vec` and the challenge, loaded from the fold's environment (region 8). -/
theorem rows_loads (hI : Inp S identity values r base n m0) {c : Cut2} (hc : c.rs.take rs0.length = rs0)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S n m0 g d) :
    (c.envAt k g d).load 8 0 8 = vA m0 ∧ (c.envAt k g d).load 8 8 8 = xA m0 := by
  have b8 : (c.envAt k g d).base 8 = fA m0 := by rw [base_rs hc (by decide)]; exact hB.f
  have hfo : (fA m0, 16) ∈ objs m0 identity values := by simp [objs]
  refine ⟨?_, ?_⟩
  · rw [load_obj hI hB.mem (env := c.envAt k g d) rfl hfo (t := 0) (by simp) (by rw [b8])]
    simp only [off, BitVec.add_zero, vA]
  · rw [load_obj hI hB.mem (env := c.envAt k g d) rfl hfo (t := 8) (by simp) (by rw [b8])]
    rfl

omit [Host] in
theorem shl_merge0 : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0))
    (BitVec.ofNat 64 4) = 0#64 := by decide

omit [Host] in
theorem shl_merge1 : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 4) = 16#64 := by decide

/-- **The cursor's peek** at run `ν`: null at the runs' end, else run `ν`, the cursor moved past it. -/
theorem peek_eval (hI : Inp S identity values r base n m0) {env : Env} (hb : SrchB identity m0 env.vars) {ν : Nat}
    (hν : ν ≤ identity.length) (hx : env.vars 40 = runA m0 ν) :
    peekS.eval env = (if ν = identity.length then 0#64 else runA m0 ν) ∧
      nextS.eval env = (if ν = identity.length then runA m0 ν else runA m0 (ν + 1)) := by
  have hra := run_addr hI hν
  have hR : runsEndS.eval env = runA m0 identity.length := runsEnd_eval hb
  have hc : SBool.eval env (.not (.cmp .eq .W64 (.var 40) runsEndS)) = !decide (ν = identity.length) := by
    show (!CmpOp.apply .eq .W64 (env.vars 40) (runsEndS.eval env)) = _
    rw [eq64, hR, hx]
    congr 1
    by_cases h : ν = identity.length
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; exact fun he => h (hra.1.mp he)
  refine ⟨?_, ?_⟩
  · show (if SBool.eval env (.not (.cmp .eq .W64 (.var 40) runsEndS)) = true then env.vars 40 else BitVec.ofNat 64 0) = _
    rw [hc, hx]
    by_cases h : ν = identity.length <;> simp [h]
  · show BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if SBool.eval env (.not (.cmp .eq .W64 (.var 40) runsEndS)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BitVec.ofNat 64 4)) (env.vars 40) = _
    rw [hc, hx, add64]
    by_cases h : ν = identity.length
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, shl_merge0, BitVec.zero_add]
    · simp only [h, decide_false, Bool.not_false, ite_true, ite_false, shl_merge1, runA]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]

/-- **A front to the window's end**, no run left: the facts at a row's fold. -/
theorem qr_end (hI : Inp S identity values r base n m0) {k0 j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hq : QH n identity values r base m0 k0 j 2 g d) (hah : Ahead identity (base + k0 + j) identity.length)
    (hd : Done values r identity base m0 k0 d') (hs : Staged values r identity g (base + k0) j d')
    (he : ∀ i ∈ sG ++ [35, 48], g' i = g i) (h34 : g' 34 = 0#64) (h36 : g' 36 = BitVec.ofNat 64 (base + n))
    (h37 : g' 37 = BitVec.ofNat 64 (base + n)) (h38 : g' 38 = 1#64) (h39 : g' 39 = 0#64)
    (h40 : g' 40 = runA m0 identity.length) (h41 : g' 41 = vA m0) (h42 : g' 42 = xA m0)
    (h35 : (g 35).toNat = base + k0 + j) (h48 : (g 48).toNat = 4) :
    QR n identity values r base m0 g' d' := by
  have hrl := hq.row_left
  have hEn : (BitVec.ofNat 64 (base + n)).toNat = base + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wend_lt hI; omega)]
  have f0 : flag (g' 34) = 0 := by rw [h34]; rfl
  have e35 : (g' 35).toNat = base + k0 + j := by rw [he 35 (by simp)]; exact h35
  refine ⟨k0, j, ?_, by rw [f0]; decide, by rw [e35, h36, hEn]; omega, by rw [he 48 (by simp)]; exact h48⟩
  rw [f0]
  refine hq.keep (fun i hi => he i (by simp [hi])) hd hs ⟨identity.length,
    ⟨by omega, fun h => absurd h (by decide), fun _ => ⟨by decide, e35, by rw [h36, hEn]; omega,
      by rw [h36, h37], by rw [h36, hEn], fun row h1 h2 => ?_⟩, fun h => by rw [h38] at h; exact absurd h (by decide),
      fun _ h => by rw [h37, hEn] at h; omega⟩,
    ⟨by rw [h38]; decide, le_rfl, fun h => by rw [h38] at h; exact absurd h (by decide),
      fun _ => .inr ⟨rfl, h39, h40⟩⟩, fun _ => ⟨h41, h42⟩⟩
  rw [h36, hEn] at h2
  simp only [Nat.zero_ne_one, iff_false]
  exact next_none hah h1

omit [Host] in
/-- **A run peeked**: the facts at the peeked run. -/
theorem qp_of {k0 j ν : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hq : QH n identity values r base m0 k0 j 2 g d) (hpos : (g 37).toNat = base + k0 + j)
    (hah : Ahead identity (base + k0 + j) ν) (hν : ν < identity.length)
    (hd : Done values r identity base m0 k0 d') (hs : Staged values r identity g (base + k0) j d')
    (he : ∀ i ∈ sG ++ [34, 35, 36, 37, 41, 42, 48], g' i = g i) (h38 : g' 38 = 1#64) (h40 : g' 40 = runA m0 (ν + 1))
    (h47 : g' 47 = runA m0 ν) (hne : runA m0 ν ≠ 0#64) (f34 : flag (g 34) = 2) (h3537 : g 35 = g 37)
    (h48 : (g 48).toNat = 4) :
    QP n identity values r base m0 g' d' := by
  have hrl := hq.row_left
  have e37 : (g' 37).toNat = base + k0 + j := by rw [he 37 (by simp)]; exact hpos
  refine ⟨k0, j, hq.keep (fun i hi => ?_) hd hs ⟨ν, ⟨by omega, fun _ => e37, fun h => absurd rfl h,
      fun h => by rw [show pkG g' 38 = g' 38 from rfl, h38] at h; exact absurd h (by decide),
      fun _ _ => by rw [show pkG g' 37 = g' 37 from rfl]; rw [e37]; exact hah⟩,
    ⟨by rw [show pkG g' 38 = g' 38 from rfl, h38]; decide, hν.le,
      fun h => by rw [show pkG g' 38 = g' 38 from rfl, h38] at h; exact absurd h (by decide),
      fun _ => .inl ⟨hν, h47, h40⟩⟩, fun h => absurd rfl h⟩,
    by rw [he 34 (by simp)]; exact f34, by rw [he 35 (by simp), he 37 (by simp)]; exact h3537,
    by rw [he 48 (by simp)]; exact h48, by rw [h38]; rfl, by rw [h47]; exact hne⟩
  have h39 : i ≠ 39 := by simp [sG] at hi; omega
  show (if i = 39 then g' 47 else g' i) = g i
  simp only [h39, ite_false]; exact he i (by simp [hi])

/-- **The next run**: no run left, a front to the window's end not covered; else the run peeked. -/
theorem n22_step (hp : Placed code k) (hI : Inp S identity values r base n m0) (hS : 448 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 440 (Out S n m0) NoH n22 (fun g d => Bs S n m0 g d ∧ QN n identity values r base m0 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k m0 440 (Out S n m0) NoH r18 (fun g d => Bs S n m0 g d ∧ QR n identity values r base m0 g d) g' st' ∨
      At2 k m0 440 (Out S n m0) NoH pk (fun g d => Bs S n m0 g d ∧ QP n identity values r base m0 g d) g' st') ∧
      K3 g g') st := by
  obtain ⟨hB, k0, j, hq, f34, h3537, h48, h38⟩ := hA.p
  have hf := hA.fixed
  have hv : ∀ i, (n22.envAt k g st.data).vars i = g i := fun _ => rfl
  have hE := endE_eval hI hf
  have hEn : (BitVec.ofNat 64 (base + n)).toNat = base + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wend_lt hI; omega)]
  have hpos := hq.it.pos (.inl rfl)
  have hrl := hq.row_left
  have h35 : (g 35).toNat = base + k0 + j := by rw [h3537]; exact hpos
  obtain ⟨ν, ok, po, -⟩ := hq.it
  have hpk1 : (g 38).toNat ≤ 1 := by have := po.1; omega
  have hRE := runsEnd_eval (g := g) hq.b1.1
  have a1 := and8_one (g 38)
  have hfl : flag (g 38) = (g 38).toNat := by unfold flag; omega
  have hra := run_addr hI po.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wN22
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the rows ended: not while the slot needs a row
    have c1 := hc.1
    simp only [SBool.eval, Sym.eval, hv, hE, ult64, hEn, h35, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    omega
  · have c1 := hc.1
    have c4 := hc.2.2.2.1
    simp only [SBool.eval, Sym.eval, hv, hE, ult64, hEn, h35, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [SBool.eval, Sym.eval, hv, hE, ult64, hEn, h35, Bool.not_eq_false', decide_eq_true_eq] at c4
    omega
  · -- one run peeked before, none: a front to the end
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 39) (g 39)) (BitVec.ofNat 64 0) = true at c2
    change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 38) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true at c3
    rw [and64, eq64, beq_iff_eq] at c2
    rw [a1, hfl] at c3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have h1 : (g 38).toNat = 1 := by omega
    have hnu : ν = identity.length := by
      rcases po.2.2.2 h1 with ⟨hl, h9, -⟩ | ⟨h, -, -⟩
      · exact absurd (h9.symm.trans c2) (hra.2 hl)
      · exact h
    have h40 : g 40 = runA m0 identity.length := by
      rcases po.2.2.2 h1 with ⟨hl, -, -⟩ | ⟨-, -, h⟩
      · omega
      · rw [h, hnu]; rfl
    let env := n22.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σN22r) (env := env) rfl (edgeOk2_low eN22r) (by decide)
    have hkp : ∀ i ∈ sG ++ [35, 39, 40, 47, 48], gOf σN22r env i = g i := gOf_keepAll rfl (by decide)
    obtain ⟨l0, l8⟩ := rows_loads hI (c := n22) rfl hB
    refine .done _ ⟨_, .inl (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := n22) (B := r18) (σ := σN22r) (p := 12)
      (Q' := QR n identity values r base m0) eN22r (by decide) (fresh2_none (by decide)) (fun _ q hq' => ?_)
      (alignC_ok hI rfl hlb) fun hk => ?_), k3_keep (by decide)⟩
    · simp only [r18, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact al0_ok (c := r18) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σN22r env 41 = (r18.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, hkp 25 (by simp [sG]),
          hq.b1.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0
      · show gOf σN22r env 42 = (r18.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, hkp 26 (by simp [sG]),
          hq.b1.2.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      have hah := ok.runs h38 (by rw [hpos]; omega)
      rw [hnu, hpos] at hah
      exact qr_end (g' := gOf _ (n22.envAt k g st.data)) hI hq hah hd hs (fun i hi => hkp i (List.mem_append.mpr ((List.mem_append.mp hi).imp id fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))) (by rw [gOf_lookup (T := .lit 0) rfl]; rfl)
        (by rw [gOf_lookup (T := endS) rfl]; exact hE) (by rw [gOf_lookup (T := endS) rfl]; exact hE)
        (by rw [gOf_lookup (T := .lit 1) rfl]; rfl) (by rw [hkp 39 (by simp)]; exact c2) (by rw [hkp 40 (by simp)]; exact h40)
        (by rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0) (by rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8)
        h35 h48
  · -- one run peeked before: it
    have c1 := hc.1
    have c2 := hc.2.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 39) (g 39)) (BitVec.ofNat 64 0) = false at c1
    change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 38) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true at c2
    rw [and64, eq64, beq_eq_false_iff_ne] at c1
    rw [a1, hfl] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have h1 : (g 38).toNat = 1 := by omega
    obtain ⟨hνl, h9, h40⟩ : ν < identity.length ∧ g 39 = runA m0 ν ∧ g 40 = runA m0 (ν + 1) := by
      rcases po.2.2.2 h1 with h | ⟨-, h9, -⟩
      · exact h
      · exact absurd h9 c1
    let env := n22.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σN22p) (env := env) rfl (edgeOk2_low eN22p) (by decide)
    have hkp : ∀ i ∈ sG ++ [34, 35, 36, 37, 40, 41, 42, 48], gOf σN22p env i = g i := gOf_keepAll rfl (by decide)
    have h25 : gOf σN22p env 25 = vA m0 := (hkp 25 (by simp [sG])).trans hq.b1.2.1
    have h26 : gOf σN22p env 26 = xA m0 := (hkp 26 (by simp [sG])).trans hq.b1.2.2
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eN22p)
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := n22) (B := pk) (σ := σN22p) (p := 12)
      (Q' := QP n identity values r base m0) eN22p (by decide)
      (fresh_by hI (by omega) hk0 ksP pk_kinds fun q b len h => ?_) (fun _ => al0_ok rfl h27)
      (fun q hq' => by cases hq') fun hk => ?_), k3_keep (by decide)⟩
    · have hq13 : q < 13 := by
        rw [Cut.regions_get] at h
        by_contra hc'; rw [List.getElem?_eq_none (by simp [pk, rs1, rs0]; omega)] at h; cases h
      rcases Nat.lt_or_ge q 12 with hq' | hq'
      · have := rs1_inK (k := k) (d := st'.data) hI hS (c := pk) rfl hfix hlb h23 h24 h27 h25 h26 q
          (by simp [rs1, rs0]; omega) b len h
        rwa [show ksP.getD q .frm = ks1.getD q .frm by
          simp only [ksP, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [ks1, ks0]; omega : q < ks1.length)]]
      · have e12 : q = 12 := by omega
        subst e12
        rw [Cut.regions_get] at h
        simp only [pk, rs1, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [show gOf σN22p env 47 = runA m0 ν by rw [gOf_lookup (T := .var 39) rfl]; exact h9]
        exact ⟨run_inK hI hνl, by decide⟩
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      have hah := ok.runs h38 (by rw [hpos]; omega)
      rw [hpos] at hah
      exact qp_of (g' := gOf _ (n22.envAt k g st.data)) hq hpos hah hνl hd hs (fun i hi => hkp i (List.mem_append.mpr ((List.mem_append.mp hi).imp id fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))) rfl (by rw [hkp 40 (by simp)]; exact h40) (by rw [gOf_lookup (T := .var 39) rfl]; exact h9) ((hra.2 hνl)) f34 h3537 h48
  · have c1 := hc.1
    have c4 := hc.2.2.2.1
    simp only [SBool.eval, Sym.eval, hv, hE, ult64, hEn, h35, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [SBool.eval, Sym.eval, hv, hE, ult64, hEn, h35, Bool.not_eq_false', decide_eq_true_eq] at c4
    omega
  · -- the cursor at the runs' end: a front to the end
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    have h0 : (g 38).toNat = 0 := by
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 38) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false at c3
      rw [a1, hfl] at c3
      simp only [Bool.not_eq_false', decide_eq_true_eq] at c3
      omega
    have hx := po.2.2.1 h0
    obtain ⟨pe, ne⟩ := peek_eval hI (env := n22.envAt k g st.data) hq.b1.1 po.2.1 hx
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (peekS.eval _) (peekS.eval _)) (BitVec.ofNat 64 0) = true at c2
    rw [and64, eq64, beq_iff_eq, pe] at c2
    have hnu : ν = identity.length := by
      by_contra h; simp only [h, ↓reduceIte] at c2; exact hra.2 (by have := po.2.1; omega) c2
    simp only [hnu, ↓reduceIte] at pe ne
    let env := n22.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σN22r') (env := env) rfl (edgeOk2_low eN22r') (by decide)
    have hkp : ∀ i ∈ sG ++ [35, 47, 48], gOf σN22r' env i = g i := gOf_keepAll rfl (by decide)
    obtain ⟨l0, l8⟩ := rows_loads hI (c := n22) rfl hB
    refine .done _ ⟨_, .inl (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := n22) (B := r18) (σ := σN22r') (p := 12)
      (Q' := QR n identity values r base m0) eN22r' (by decide) (fresh2_none (by decide)) (fun _ q hq' => ?_)
      (alignC_ok hI rfl hlb) fun hk => ?_), k3_keep (by decide)⟩
    · simp only [r18, al1, al0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact al0_ok (c := r18) rfl h27 _ (List.mem_singleton_self _)
      · show gOf σN22r' env 41 = (r18.envAt k _ st'.data).base 10 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[10].1 = 25 from rfl, hkp 25 (by simp [sG]),
          hq.b1.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0
      · show gOf σN22r' env 42 = (r18.envAt k _ st'.data).base 11 + BitVec.ofInt 64 0
        rw [base_rs (rs := rs1) rfl (by decide), show rs1[11].1 = 26 from rfl, hkp 26 (by simp [sG]),
          hq.b1.2.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      have hah := ok.runs h38 (by rw [hpos]; omega)
      rw [hnu, hpos] at hah
      exact qr_end (g' := gOf _ (n22.envAt k g st.data)) hI hq hah hd hs (fun i hi => hkp i (List.mem_append.mpr ((List.mem_append.mp hi).imp id fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))) (by rw [gOf_lookup (T := .lit 0) rfl]; rfl)
        (by rw [gOf_lookup (T := endS) rfl]; exact hE) (by rw [gOf_lookup (T := endS) rfl]; exact hE)
        (by rw [gOf_lookup (T := .lit 1) rfl]; rfl) (by rw [gOf_lookup (T := peekS) rfl]; exact pe) (by rw [gOf_lookup (T := nextS) rfl]; exact ne)
        (by rw [gOf_lookup (T := .load 8 0 8) rfl]; exact l0) (by rw [gOf_lookup (T := .load 8 8 8) rfl]; exact l8)
        h35 h48
  · -- the cursor at a run: it peeked
    have c1 := hc.1
    have c2 := hc.2.1
    have h0 : (g 38).toNat = 0 := by
      change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 38) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false at c2
      rw [a1, hfl] at c2
      simp only [Bool.not_eq_false', decide_eq_true_eq] at c2
      omega
    have hx := po.2.2.1 h0
    obtain ⟨pe, ne⟩ := peek_eval hI (env := n22.envAt k g st.data) hq.b1.1 po.2.1 hx
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (peekS.eval _) (peekS.eval _)) (BitVec.ofNat 64 0) = false at c1
    rw [and64, eq64, beq_eq_false_iff_ne, pe] at c1
    have hnu : ν ≠ identity.length := fun h => by simp only [h, ↓reduceIte] at c1; exact c1 rfl
    have hνl : ν < identity.length := by have := po.2.1; omega
    simp only [hnu, ↓reduceIte] at pe ne
    let env := n22.envAt k g st.data
    obtain ⟨hlb, h23, h24, h27⟩ := hB.keep (σ := σN22p') (env := env) rfl (edgeOk2_low eN22p') (by decide)
    have hkp : ∀ i ∈ sG ++ [34, 35, 36, 37, 41, 42, 48], gOf σN22p' env i = g i := gOf_keepAll rfl (by decide)
    have h25 : gOf σN22p' env 25 = vA m0 := (hkp 25 (by simp [sG])).trans hq.b1.2.1
    have h26 : gOf σN22p' env 26 = xA m0 := (hkp 26 (by simp [sG])).trans hq.b1.2.2
    have hk0 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hfix := fixed_gOf (env := env) hf rfl (edgeOk2_low eN22p')
    refine .done _ ⟨_, .inr (lstep hI hS hA rfl rfl rfl rfl hm hpc (A := n22) (B := pk) (σ := σN22p') (p := 12)
      (Q' := QP n identity values r base m0) eN22p' (by decide)
      (fresh_by hI (by omega) hk0 ksP pk_kinds fun q b len h => ?_) (fun _ => al0_ok rfl h27)
      (fun q hq' => by cases hq') fun hk => ?_), k3_keep (by decide)⟩
    · have hq13 : q < 13 := by
        rw [Cut.regions_get] at h
        by_contra hc'; rw [List.getElem?_eq_none (by simp [pk, rs1, rs0]; omega)] at h; cases h
      rcases Nat.lt_or_ge q 12 with hq' | hq'
      · have := rs1_inK (k := k) (d := st'.data) hI hS (c := pk) rfl hfix hlb h23 h24 h27 h25 h26 q
          (by simp [rs1, rs0]; omega) b len h
        rwa [show ksP.getD q .frm = ks1.getD q .frm by
          simp only [ksP, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [ks1, ks0]; omega : q < ks1.length)]]
      · have e12 : q = 12 := by omega
        subst e12
        rw [Cut.regions_get] at h
        simp only [pk, rs1, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [show gOf σN22p' env 47 = runA m0 ν by rw [gOf_lookup (T := peekS) rfl]; exact pe]
        exact ⟨run_inK hI hνl, by decide⟩
    · obtain ⟨hd, hs⟩ := hq.mem hI (by omega) hf hk
      have hah := ok.runs h38 (by rw [hpos]; omega)
      rw [hpos] at hah
      exact qp_of (g' := gOf _ (n22.envAt k g st.data)) hq hpos hah hνl hd hs (fun i hi => hkp i hi) (by rw [gOf_lookup (T := .lit 1) rfl]; rfl) (by rw [gOf_lookup (T := nextS) rfl]; exact ne) (by rw [gOf_lookup (T := peekS) rfl]; exact pe) ((hra.2 hνl)) f34 h3537 h48

end

end

end ProverAsm.Bus.X64.FoldWindow
