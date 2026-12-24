module

public import ProverAsm.Layout.FillJob.Keccak.ColTail

/-!
# `KECCAK`'s fill's trampoline: a column's streaming loop and tail

`c2555_step`: the streaming loop (`ntLoop` over `loop_iter`) copies the middle, to `c2566`.
`c2566_step`: to the tail's copy. `c2497_step`: `memcpy` of the rest, the column's rows of the
window written (`colDone_fill`), to `c2507`. `c2507_step`: to the next column or, after the last,
to the task's end.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of ntLoop)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A word of a cut whose regions are not born is off the outer memory.** -/
theorem At2.wordNotOut (hA : At2 k m0 fsz Out H A P g st) (hborn : A.born = [])
    (hfit : ∀ w ∈ A.words, w.off + w.n ≤ ((A.rs[w.r]?).map (·.2)).getD 0) {w : Write} (hw : w ∈ A.words)
    {i : Nat} (hi : i < w.n) :
    ¬ Out ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  have hf := hfit w hw
  cases e : A.rs[w.r]? with
  | none => rw [e] at hf; simp at hf; omega
  | some p =>
    rw [e] at hf
    simp only [Option.map_some, Option.getD_some] at hf
    have hr : (A.regions g)[w.r]? = some (g p.1, p.2) := by rw [Cut.regions_get, e]; rfl
    have hb : (A.envAt k g st.data).base w.r = g p.1 := by
      show (((A.regions g)[w.r]?).map (·.1)).getD 0 = _
      rw [hr]; rfl
    rw [hb]
    exact hA.outer w.r _ _ hr (by rw [hborn]; exact List.not_mem_nil) _ (by omega)

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The streaming loop's head at offset `0`, from `c2555`. -/
theorem lok_2555 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2555 (P2555 x) g st) :
    LOk st.data (dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat))
      (srcA x (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat))
      (midN x (g 26).toNat (g 40).toNat) 0 := by
  obtain ⟨⟨⟨⟨⟨-, ht, -, -, -⟩, -, -⟩, ⟨c40, -, c42, -, -⟩, -⟩, ⟨hw, -, -, -, -, -⟩, -⟩, h61, hpos, h70, h72⟩ := hA.p
  have t26 : 32 * (g 26).toNat < x.a.height := hx.task_lt ht.2.1
  have hk : Kept x.m0.dmem st.data.dmem := hA.kept
  set t := (g 26).toNat
  set c := (g 40).toNat
  have hhl := head_mid_le (x := x) t c
  have hmod := midN_mod (x := x) t c
  have hr8 := rows_le (x := x) t26
  have hge : 64 ≤ 8 * rowsOf x t - headN x t c := by unfold midN at hpos hmod; omega
  have hal := head_align (x := x) hge
  have wB := hx.winByte hw t26 (i := 0) (by omega)
  rw [BitVec.add_zero] at wB
  have sB := hx.srcByte c40 (i := 0) (by decide)
  rw [BitVec.add_zero] at sB
  have hlt := headN_lt (x := x) t c
  have dA : (dstA x t c + BitVec.ofNat 64 (headN x t c)).toNat = (dstA x t c).toNat + headN x t c :=
    toNat_add_ofNat_of (by omega)
  have sA : (srcA x c + BitVec.ofNat 64 (headN x t c)).toNat = (srcA x c).toNat + headN x t c :=
    toNat_add_ofNat_of (by omega)
  have hmle : midN x t c ≤ 256 := by have := hr8.2.2; omega
  have z : ∀ v : BitVec 64, v + BitVec.ofNat 64 0 = v := fun v ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, by omega, hmod, rfl, by omega, by rw [dA]; exact hal, fun j hj ↦ ?_,
    by rw [z, dA]; omega, fun j hj ↦ ?_, by rw [z, sA]; omega, ?_⟩
  · exact (hA.m.regs .r12 (.var 70) (by decide)).trans h70
  · exact (hA.m.regs .rcx (.var 72) (by decide)).trans h72
  · rw [hA.m.regs .rax (.var 61) (by decide)]
    show g 61 = _
    rw [← h61, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact hA.m.regs .rdx (.lit 0) (by decide)
  · rw [z, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    have := hx.winByte hw t26 (i := headN x t c + j) (by omega)
    exact (hx.rowsByte this.2.2 ht.1 ht.2.1 hk).2.2.2
  · rw [z, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact hk _ (isSome_of_not_unm (hx.stackOff (hx.srcByte c40 (i := headN x t c + j) (by omega)).2.2.1).2.1)
  · rw [z, z, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos (midN x t c) with h0 | h0
    · omega
    · refine (apart_stack (x := x) h0 h0 (fun j hj ↦ ?_) fun j hj ↦ ?_).symm
      · rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
        exact (hx.srcByte c40 (i := headN x t c + j) (by omega)).2.2.1
      · rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
        have := hx.winByte hw t26 (i := headN x t c + j) (by omega)
        exact (hx.rowsByte this.2.2 ht.1 ht.2.1 hk).2.1

omit [Host] in
theorem c2566_regs : ∀ p ∈ c2566.regs, c2555.S.reg p.1 = some p.2 ∧ p.1 ≠ .rdx ∧ p.1 ≠ .rsi := by decide

omit [Host] in
theorem c2555_fit : ∀ w ∈ c2555.words, w.off + w.n ≤ ((c2555.rs[w.r]?).map (·.2)).getD 0 := by decide

omit [Host] in
theorem c2566_words : c2566.words = c2555.words := rfl

omit [Host] in
theorem c2555_avoids : ∀ w ∈ c2555.words, symAvoids [] w.v = true := by decide

omit [Host] in
theorem c2566_labels : ∀ p ∈ c2566.labels, c2555.labels.lookup p.1 = some p.2 := by decide

/-- **The streaming loop**: from `c2555`, the middle copied, to `c2566`. -/
theorem c2555_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2555 (P2555 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k x.m0 48 x.Out NoH c2566 (P2566 x) g st') st := by
  have hP := hA.p
  obtain ⟨⟨hP14, hcg, hcb⟩, h61, hpos, -, -⟩ := hP
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, -, hbuf⟩, ⟨c40, c41, c42, c43, c44⟩, -⟩ := hP14
  obtain ⟨hw, -, -, -, -, -⟩ := hcg
  set t := (g 26).toNat
  set c := (g 40).toNat
  have t26 : 32 * t < x.a.height := hx.task_lt ht.2.1
  have hl := lok_2555 hx hA
  set Ad := dstA x t c + BitVec.ofNat 64 (headN x t c)
  set Sv := srcA x c + BitVec.ofNat 64 (headN x t c)
  set B := midN x t c
  have z : ∀ v : BitVec 64, v + BitVec.ofNat 64 0 = v := fun v ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hnwA : NoWrap Ad B := by have := hl.dstNoWrap; rw [z, Nat.sub_zero] at this; exact this
  have hnwS : NoWrap Sv B := by have := hl.srcNoWrap; rw [z, Nat.sub_zero] at this; exact this
  have hapA : Apart Ad B Sv B := by have := hl.apart; rw [z, z, Nat.sub_zero] at this; exact this
  have est : st = ⟨st.data, Host.addrOf (k + lAt)⟩ := by
    obtain ⟨d, pc⟩ := st
    have := hA.pc
    simp only at this
    rw [this]; rfl
  have hloop := ntLoop (head := Host.addrOf (k + lAt)) (out := Host.addrOf (k + lOut))
    (fun c m ↦ LOk m Ad Sv B c)
    (fun m m' ↦ (∀ r : Reg64, r ≠ Reg64.rdx → r ≠ Reg64.rsi → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df)
    (fun h1 h2 ↦ ⟨fun r a b ↦ (h2.1 r a b).trans (h1.1 r a b), h2.2.trans h1.2⟩)
    hnwA hnwS hapA (fun c' m _ h ↦ loop_iter hp c' m h)
    (B / 64 - 1) (c := 0) (by have := midN_mod (x := x) t c; omega) hl
  rw [est]
  refine hloop.mono fun st' ⟨hpc, hcp, hso, hkp, hkeep, hdf'⟩ ↦ ?_
  rw [z, z, Nat.sub_zero] at hcp
  rw [z, Nat.sub_zero] at hso
  have hk0 : Kept x.m0.dmem st.data.dmem := hA.kept
  have hr8 := rows_le (x := x) t26
  have hhm := head_mid_le (x := x) t c
  have rowsW : ∀ a, InRange Ad B a → RowsAt x t c a := fun a h ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_off h
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact (hx.winByte (t := t) (c := c) hw t26 (i := headN x t c + i) (by omega)).2.2
  have hOut : ∀ a, InRange Ad B a → x.Out a := fun a h ↦
    .inr (.inr (.inr (.inr (rowsAt_out (rowsW a h) ht.1 ht.2.1))))
  let envA := c2555.envAt k g st.data
  let envB := c2566.envAt k g st'.data
  have evEq : ∀ p ∈ c2566.regs, p.2.eval envA = p.2.eval envB := by
    intro p hp
    simp only [c2566, colBase, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine At2.ofPiece (B := c2566) (H' := NoH) (W := InRange Ad B) hA hpc rfl rfl rfl (fun q hq ↦ hq)
    (fun _ h ↦ h) hkp hso (fun a h ↦ .inr (.inr (.inl (hOut a h)))) (fun p hp ↦ ?_) (fun w hw' ↦ ?_)
    c2566_labels (colAliases rfl rfl (by rw [c44, f25])) (fun q hq ↦ ?_) rfl ?_
  · obtain ⟨hpA, h1, h2⟩ := c2566_regs p hp
    rw [hkeep p.1 h1 h2, hA.m.regs p.1 p.2 hpA, evEq p hp]
  · rw [c2566_words] at hw'
    refine ⟨hw', (eval_avoids (J := []) (env := c2555.envAt k g st.data) (env' := c2566.envAt k g st'.data)
      (fun _ _ ↦ rfl) _ (c2555_avoids w hw')).symm, fun i hi h ↦ ?_⟩
    exact At2.wordNotOut hA rfl c2555_fit hw' hi (hOut _ h)
  · simp only [c2566, colBase, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · -- the facts after the loop
    have hP' := hA.p.1.1.frame hx hkp hso (fun a h ↦ .inr ⟨c, le_rfl, rowsW a h⟩) (hdf'.trans hdf)
    refine ⟨hP', hA.p.1.2.1, h61, ?_⟩
    refine ColBytes.ext (hA.p.1.2.2) (fun i hi ↦ hso _ fun h ↦ ?_) fun j hj ↦ ?_
    · have hi' : i < headN x t c := hi
      have hw0 := hx.winByte (t := t) (c := c) hw t26 (i := i) (by have := headN_le (x := x) t c; omega)
      have hnw' : Ad.toNat + B ≤ 2 ^ 64 := hnwA
      have hAd : Ad.toNat = (dstA x t c).toNat + headN x t c := by
        show (dstA x t c + BitVec.ofNat 64 (headN x t c)).toNat = _
        exact toNat_add_ofNat_of (by omega)
      rw [inRange_iff hnw', hAd, hw0.1] at h
      omega
    · have := hcp j hj
      rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add, ProverAsm.Witness.X64.Tramp.add_ofNat_add] at this
      rw [this]
      exact bufAt_byte hbuf c40 (by have := hr8.2.2; have := hhm; have : j < B := hj; omega)

/-- The copy's ghosts under other ghosts that agree from `20` to `49`. -/
theorem CopyG.congr {g g' : Nat → BitVec 64} (h : CopyG x g) (e : ∀ j, 20 ≤ j → j < 50 → g' j = g j) :
    CopyG x g' := by
  obtain ⟨hw, h45, h46, h4647, h48, h49⟩ := h
  have e26 := e 26 (by decide) (by decide)
  have e40 := e 40 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e40]; exact hw
  · rw [e 45 (by decide) (by decide), e40]; exact h45
  · rw [e 46 (by decide) (by decide), e26, e40]; exact h46
  · rw [e 46 (by decide) (by decide), e 47 (by decide) (by decide), e26]; exact h4647
  · rw [e 48 (by decide) (by decide), e26, e40]; exact h48
  · rw [e 49 (by decide) (by decide), e40]; exact h49

/-- **After the streaming loop**: to the tail's copy. -/
theorem c2566_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2566 (P2566 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c2497 (P2497 x) g' st' ∧ g' 26 = g 26 ∧ g' 40 = g 40) st := by
  obtain ⟨hP14, hcg, h61, hcb⟩ := hA.p
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, -, -, -, hdf⟩, -, -⟩, ⟨-, -, -, -, c44⟩, -⟩ := id hP14
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2566 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c2566.envAt k g st.data
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (lim := []) chk_2566.1
  have hg : ∀ j, j ≠ 50 → gOf σ2497b env j = g j := fun j a ↦ by
    show (sv σ2497b j).eval env = g j
    simp only [sv, σ2497b, List.lookup, show (j == 50) = false by simpa using a, Option.getD_none]
    rfl
  refine .done _ ⟨_, hA.next hm hpc (B := c2497) (σ := σ2497b) (p := 8) (lim := []) chk_2566.2
    (fresh2_none (by decide))
    (colAliases rfl rfl (by
      show gOf σ2497b env 44 = gOf σ2497b env 25 + BitVec.ofNat 64 (16 * (gOf σ2497b env 40).toNat)
      rw [hg 44 (by decide), hg 25 (by decide), hg 40 (by decide), c44, f25])) ?_
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
    ⟨(hP14.walk hx hk hW (hm.df.trans hdf)).congr fun j a b ↦ hg j (by omega),
      hcg.congr fun j a b ↦ hg j (by omega),
      show (g 61).toNat = midN x (gOf σ2497b env 26).toNat (gOf σ2497b env 40).toNat by
        rw [hg 26 (by decide), hg 40 (by decide)]; exact h61,
      by rw [hg 26 (by decide), hg 40 (by decide)]; exact hcb.frame hW fun i _ h ↦ noLim _ h⟩,
    hg 26 (by decide), hg 40 (by decide)⟩
  intro q hq
  simp only [c2497, colBase, base, List.mem_singleton] at hq
  subst hq
  exact alignAt_ok (o := 8) hx (show gOf σ2497b env 20 = _ from (hg 20 (by decide)).trans f20) (by decide) (by decide)

/-- **The tail's copy**: `memcpy` of the rest, the column's rows of the window written. -/
theorem c2497_step (hp : Placed code k) (hx : Ok x) (hmc : MemcpySpec x.Sb) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c2497 (P2497 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c2507 (P2507 x) g' st' ∧ g' 26 = g 26 ∧ g' 40 = g 40) st := by
  obtain ⟨hP14, hcg, h50, hcb⟩ := hA.p
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, -, hbuf⟩, ⟨c40, c41, c42, c43, c44⟩, hcd⟩ := hP14
  obtain ⟨hw, h45, h46, h4647, h48, h49⟩ := hcg
  set t := (g 26).toNat
  set c := (g 40).toNat
  have h17 := g17_of hA
  have t26 : 32 * t < x.a.height := hx.task_lt ht.2.1
  have hr8 := rows_le (x := x) t26
  have hhm := head_mid_le (x := x) t c
  have hmod := midN_mod (x := x) t c
  have hhl := headN_lt (x := x) t c
  let env := c2497.envAt k g st.data
  obtain ⟨-, b4, -, -, -, r4, -, -⟩ := base_rsC (k := k) (g := g) (d := st.data) (c := c2497) rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2497 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hWS, hrsp, hrdi, hrsi, hrdx, hok⟩ := chk_2497
  have hW := hm.sameOutside_within hA.wf (lim := limR) hWS
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e50 : g 50 = BitVec.ofNat 64 (midN x t c) := by rw [← h50, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e46 : g 46 = BitVec.ofNat 64 (headN x t c) := by rw [← h46, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hoff : tailOffE.eval env = BitVec.ofNat 64 (headN x t c + midN x t c) := by
    show BinOp.apply .or .W64 (g 50) (g 46) = _
    rw [tailOff_eval (by rw [h50]; exact hmod) (by rw [h46]; exact hhl), e50, e46, ← BitVec.ofNat_add,
      Nat.add_comm]
  have hr : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [b4, show g 20 = x.fr - 8#64 from f20, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = dstA x t c + BitVec.ofNat 64 (headN x t c + midN x t c) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show BinOp.apply .add .W64 (tailOffE.eval env) (g 48) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [hoff, h48, BitVec.add_comm]
  have hsi : reg st1.data .rsi = srcA x c + BitVec.ofNat 64 (headN x t c + midN x t c) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show BinOp.apply .add .W64 (tailOffE.eval env) (g 49) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [hoff, h49, BitVec.add_comm]
  have hdx : (reg st1.data .rdx).toNat = 8 * rowsOf x t - (headN x t c + midN x t c) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BinOp.apply .and .W32 (g 47) (BitVec.ofNat 64 63)).toNat = _
    rw [tailN_eval (by have := hr8.2.2; omega)]
    unfold midN; omega
  obtain ⟨hpre, hpost⟩ := hx.winCopy (n0 := headN x t c + midN x t c) hw c40 t26 (by omega) hr hk1 hdi hsi hdx
    (hm.df.trans hdf) ht.1 ht.2.1
  refine (At2.call hA hm hpc (B := c2507) hmc hpre rfl (σ := []) (res := []) (resM := []) (p := 8)
    (lim := limR) (clim := limR) (cp := [])
    (Rc := fun a ↦ InRange (dstA x t c + BitVec.ofNat 64 (headN x t c + midN x t c))
      (8 * rowsOf x t - (headN x t c + midN x t c)) a ∨ ProverAsm.Runtime.scratch st1.data x.Sb a)
    hok fun st2 ⟨hpost2, hdf2⟩ ↦ ?_).mono fun st2 h ↦ ⟨_, h, rfl, rfl⟩
  obtain ⟨hcp, hso, hkp, hsv⟩ := hpost st2.data hpost2
  have rows : ∀ p, InRange (dstA x t c + BitVec.ofNat 64 (headN x t c + midN x t c))
      (8 * rowsOf x t - (headN x t c + midN x t c)) p → RowsAt x t c p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_off hp
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact (hx.winByte hw t26 (i := headN x t c + midN x t c + i) (by omega)).2.2
  have hg : ∀ j, gC [] [] [] env st2.data j = g j := fun _ ↦ rfl
  refine ⟨hx.copyEff hA rfl hr hk1 rows ht.1 ht.2.1 hso hkp hsv, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    colAliases rfl rfl (by show g 44 = g 25 + _; rw [c44, f25]; rfl), ?bd, ?cov, ?post⟩
  case bd =>
    intro q hq
    simp only [c2507, colBase, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  case cov =>
    exact fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  case post =>
    have hs02 := hW.trans hso
    have hk02 : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hkp
    have hwalk : ∀ a, InLim env limR a → scratchRet x.m0 x.S a ∧ ¬ InRange (bufA x) 35072 a :=
      fun a h ↦ hx.frameLow (fun q hq ↦ by
        simp only [limR, List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) (by rw [r4, f20]) h
    have hP2 : P2514 x g st2.data := hA.p.1.frame hx hk02 hs02 (fun a h ↦ by
      rcases h with h | h | h
      · exact .inl (hwalk a h)
      · exact .inr ⟨c, le_rfl, rows a h⟩
      · have hl := (hx.callee hr hk1).2.2 a h
        exact .inl ⟨hx.outLow hl, hx.lowNotBuf hl⟩) hdf2
    obtain ⟨hP1, hcG, hcd2⟩ := hP2
    -- the column's bytes: the prefix, then the tail's copy
    have hall : ColBytes x t c (8 * rowsOf x t) st2.data.dmem := by
      have := ColBytes.ext (m := 8 * rowsOf x t - (headN x t c + midN x t c)) hcb
        (fun i hi ↦ hs02 _ fun h ↦ ?_) fun j hj ↦ ?_
      · rwa [show headN x t c + midN x t c + (8 * rowsOf x t - (headN x t c + midN x t c)) = 8 * rowsOf x t by
          omega] at this
      · have hwi := hx.winByte hw t26 (i := i) (by omega)
        rcases h with h | h | h
        · exact (hx.rowsByte hwi.2.2 ht.1 ht.2.1 hk1).2.1 (hwalk _ h).1
        · obtain ⟨j, hj, he⟩ := eq_add_off h
          rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add] at he
          have hwj := hx.winByte hw t26 (i := headN x t c + midN x t c + j) (by omega)
          have := congrArg BitVec.toNat he
          rw [hwi.1, hwj.1] at this
          omega
        · exact (hx.rowsByte hwi.2.2 ht.1 ht.2.1 hk1).2.1 (hx.outLow ((hx.callee hr hk1).2.2 _ h))
      · have hin := (hx.bufCol c40 (i := headN x t c + midN x t c + j)
          (by have := hr8.2.2; omega)).2
        rw [← srcA_eq] at hin
        rw [hcp j hj, hW _ fun h ↦ (hwalk _ h).2 hin]
        exact bufAt_byte hbuf c40 (by have := hr8.2.2; omega)
    exact (show P2507 x g st2.data from ⟨hP1, hcG, colDone_fill hcd2 hw.1 hw.2 (by simpa [runRows] using t26) hall⟩)

/-- **After the tail's copy**: the next column, or the task's end after the last. -/
theorem c2507_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2507 (P2507 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c52 (P52 x) g' st' ∧ g' 26 = g 26) ∨
      (∃ g', At2 k x.m0 48 x.Out NoH c2514 (P2514 x) g' st' ∧ g' 26 = g 26 ∧
        (g' 40).toNat = (g 40).toNat + 1)) st := by
  have hP := hA.p
  obtain ⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, -, -⟩, ⟨c40, c41, c42, c43, c44⟩, -⟩ := hP
  have h17 := g17_of hA
  let env := c2507.envAt k g st.data
  have hc137 := cond137 (E := env) c40
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2507 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (lim := []) chk_2507.1
    have hP1 := hA.p.1.frame hx hk hW (fun a h ↦ (noLim a h).elim) (hm.df.trans hdf)
    have hcd := colDone_frame hx hA.p.2.2 hW fun a h ↦ (noLim a h).elim
  · have h1 : SBool.eval env (.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 137)) = true := hc.1
    rw [hc137, decide_eq_true_iff] at h1
    have h1' : (g 40).toNat + 1 = 137 := h1
    obtain ⟨⟨hB, hT, ⟨σ, hrc⟩, hdone, -⟩, -, -⟩ := hP1
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c52) (σ := []) (p := 7) (lim := []) chk_2507.2.1
      (fresh2_none (by decide)) ?_ ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨hB, hT, ⟨σ, hrc⟩, done_succ hx hdone (by rw [← h1']; exact hcd), hm.df.trans hdf⟩, rfl⟩)
    · intro q hq
      simp only [c52, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
    · intro q hq
      simp only [c52, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · have h1 : SBool.eval env (.cmp .eq .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 137)) = false := hc.1
    rw [hc137, decide_eq_false_iff_not] at h1
    have h1' : ¬ (g 40).toNat + 1 = 137 := h1
    have e40 : (g 40 + 1#64).toNat = (g 40).toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    let g' := gOf σCn env
    have hg : ∀ j, j ≠ 40 → j ≠ 41 → j ≠ 44 → g' j = g j := fun j a b c ↦ by
      show (sv σCn j).eval env = g j
      simp only [sv, σCn, List.lookup, show (j == 40) = false by simpa using a,
        show (j == 41) = false by simpa using b, show (j == 44) = false by simpa using c, Option.getD_none]
      rfl
    have g40 : (g' 40).toNat = (g 40).toNat + 1 := e40
    have g41 : g' 41 = 256#64 + g 41 := rfl
    have g44 : g' 44 = x.y.wo + BitVec.ofNat 64 (16 * ((g 40).toNat + 1)) := by
      show g 25 + (g 40 + 1#64) <<< shiftCount .W64 4#64 = _
      rw [shiftCount4, shl4, e40, f25]
    have g25 : g' 25 = x.y.wo := (hg 25 (by decide) (by decide) (by decide)).trans f25
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c2514) (σ := σCn) (p := 7) (lim := []) chk_2507.2.2
      (fresh7 hx rfl rfl rfl (hA.kept.trans hk) h17 f20 (c := (g 40).toNat + 1) (by omega) g44)
      (colAliases rfl rfl (by show g' 44 = g' 25 + _; rw [g44, g25, g40]))
      ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨hP1.congr fun j a b ↦ hg j (by omega) (by omega) (by omega),
        ⟨show (g' 40).toNat < 137 by rw [g40]; omega,
          show g' 41 = srcA x (g' 40).toNat + 32#64 by rw [g41, c41, g40, srcA_succ]; ac_rfl,
          show (g' 42).toNat = 8 * rowsOf x (g' 26).toNat by
            rw [hg 42 (by decide) (by decide) (by decide), hg 26 (by decide) (by decide) (by decide)]; exact c42,
          show g' 43 = g' 42 by
            rw [hg 42 (by decide) (by decide) (by decide), hg 43 (by decide) (by decide) (by decide)]; exact c43,
          show g' 44 = _ by rw [g44, g40]⟩,
        show ColDone x (g' 26).toNat (g' 40).toNat st'.data.dmem by
          rw [g40, hg 26 (by decide) (by decide) (by decide)]; exact hcd⟩,
      hg 26 (by decide) (by decide) (by decide), g40⟩)
    intro q hq
    simp only [c2514, colBase, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g' 20 = _ from (hg 20 (by decide) (by decide) (by decide)).trans f20)
      (by decide) (by decide)

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
