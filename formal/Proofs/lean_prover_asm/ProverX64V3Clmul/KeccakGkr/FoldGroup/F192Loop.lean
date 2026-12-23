module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.F192Exec
public import ProverAsm.Runtime.Bytes

/-!
# `fold_group`'s `F192` assembly loop (x86-64)

`f192_iter`: one pass, checked by `f192Ok`: the 96 bytes at `outR` hold the rows `4 j` to `4 j + 3`
of the three limbs as `F192`s (byte `8 t + b` is byte `b` of the word at `f192Off t` of the words'
window `RSP + RAX + fOff`), the rest of memory kept. `f192_loop`: the sixteen passes from RAX `-512`
write the 64 elements at `out`: byte `24 q + 8 k + b` is byte `b` of row `q` of limb `k`, at
`512 k + 8 q` of the limbs' buffer `RSP + fOff - 512`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- RAX at pass `j`, `32 j - 512`. -/
def raxF (j : Nat) : BitVec 64 := BitVec.ofNat 64 (32 * j) - 512#64

/-- **The model's byte** `o < 1536` of the 64 elements, from the limbs' words in `d` at `B`: byte
`o % 8` of row `o / 24` of limb `o % 24 / 8`. -/
def f192Byte (d : DataMem) (B : BitVec 64) (o : Nat) : UInt8 :=
  Sym.byteOf (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf d
    (B + BitVec.ofNat 64 (512 * (o % 24 / 8) + 8 * (o / 24))) 8)) (o % 8)

/-- The words a pass reads: `RSP + RAX + fOff`. -/
def fWin (fOff : Nat) (m : MachineData) : BitVec 64 := reg m .rsp + reg m .rax + BitVec.ofNat 64 fOff

end

public section

theorem f192Ok_spec {blk : List Directive} {fOff : Nat} {outR : Reg64} {lbl : Label}
    (hok : f192Ok blk fOff outR lbl = true) :
    ∃ S, exec blk (f192S0 fOff outR) = some (S, .cond f192Cond lbl) ∧
      S.reg .rax = some (.bin .add .W64 (.lit 32) (.reg .rax)) ∧
      S.reg outR = some (.bin .add .W64 (.lit 96) (.reg outR)) ∧
      (∀ r, r ≠ .rax → r ≠ outR → S.reg r = some (.reg r)) ∧
      (∀ w ∈ S.mem, w.r = 1 ∧ w.n = 8 ∧ w.off % 8 = 0 ∧ w.off + 8 ≤ 96) ∧
      ∀ t < 12, ∃ v, findWrite 1 (8 * t) S.mem = some (v, 0) ∧ qnorm v = .load 0 (f192Off t) 8 := by
  unfold f192Ok at hok
  generalize exec blk (f192S0 fOff outR) = res at hok ⊢
  match res, hok with
  | some (S, x), hok =>
    simp only [f192EndOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hx, hax⟩, hor⟩, hr⟩, hw⟩, hf⟩ := hok
    subst hx
    refine ⟨S, rfl, hax, hor, fun r h1 h2 ↦ ?_, fun w hm ↦ ?_, fun t ht ↦ ?_⟩
    · rcases hr r (mem_allRegs r) with (h | h) | h
      · exact absurd (Reg64.eq_of_beq h) h1
      · exact absurd (Reg64.eq_of_beq h) h2
      · exact h
    · have := hw w hm
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    · have := hf t ht
      split at this
      · rename_i v hv
        exact ⟨v, hv, by simpa using this⟩
      · cases this

/-- In writes of 8 aligned bytes in region `r`, the write at byte `8 q + b` is the one at `8 q`. -/
theorem findWrite_aligned' {r q b : Nat} (hb : b < 8) : ∀ {ws : List Write},
    (∀ w ∈ ws, w.r = r ∧ w.n = 8 ∧ w.off % 8 = 0) →
    findWrite r (8 * q + b) ws = (findWrite r (8 * q) ws).map fun p ↦ (p.1, p.2 + b)
  | [], _ => rfl
  | w :: ws, hws => by
    obtain ⟨hr, hn, ho⟩ := hws w List.mem_cons_self
    rw [findWrite_cons, findWrite_cons]
    by_cases hc : w.off ≤ 8 * q ∧ 8 * q < w.off + w.n
    · rw [ite_eq_left ⟨hr, by omega, by omega⟩, ite_eq_left ⟨hr, hc⟩]
      show some (w.v, 8 * q + b - w.off) = some (w.v, 8 * q - w.off + b)
      congr 2
      omega
    · rw [ite_eq_right (fun h ↦ hc ⟨by omega, by omega⟩), ite_eq_right (fun h ↦ hc h.2),
        findWrite_aligned' hb fun w hw ↦ hws w (List.mem_cons_of_mem _ hw)]

end

public section
variable [Host]

/-- **One pass of the `F192` loop**, checked by `f192Ok`. -/
theorem f192_iter {blk : List Directive} {off fOff : Nat} {outR : Reg64} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog off) (hok : f192Ok blk fOff outR lbl = true)
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf off) (st : MachineState)
    (hpc : st.pc = Host.addrOf off)
    (hwm : Mapped st.data.dmem (fWin fOff st.data) 1056) (hwn : NoWrap (fWin fOff st.data) 1056)
    (hom : Mapped st.data.dmem (reg st.data outR) 96) (hon : NoWrap (reg st.data outR) 96)
    (hap : Apart (reg st.data outR) 96 (fWin fOff st.data) 1056) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if 32#64 + reg st.data .rax = 0#64 then Host.addrOf (off + blk.length)
        else Host.addrOf off) ∧
      reg st'.data .rax = 32#64 + reg st.data .rax ∧
      reg st'.data outR = 96#64 + reg st.data outR ∧
      (∀ r, r ≠ .rax → r ≠ outR → reg st'.data r = reg st.data r) ∧
      (∀ a, st'.data.dmem.get? a = if (a - reg st.data outR).toNat < 96
        then some (Sym.byteOf (BitVec.ofNat 64 (ProverAsm.Runtime.wordOf st.data.dmem
          (fWin fOff st.data + BitVec.ofNat 64 (f192Off ((a - reg st.data outR).toNat / 8))) 8))
          ((a - reg st.data outR).toNat % 8))
        else st.data.dmem.get? a) ∧
      st'.data.df = st.data.df) st := by
  obtain ⟨S, hx, hax, hor, hr, hwr, hf⟩ := f192Ok_spec hok
  set m := st.data with hmdef
  let env : Env := { Env.ofMachine m [(fWin fOff m, 1056), (reg m outR, 96)] with roRegions := [0] }
  have hb0 : env.base 0 = fWin fOff m := rfl
  have hb1 : env.base 1 = reg m outR := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hwm, hwn⟩, ⟨hom, hon⟩, trivial⟩ ?_
    intro r r' b b' l l' hro hne h1 h2
    have hr1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2 := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil, List.mem_cons,
      List.not_mem_nil] at hro hr1 hr2 h1 h2
    have : r = 1 := by omega
    subst this
    have : r' = 0 := by omega
    subst this
    obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj
    obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
    exact hap
  have hm : Match env (f192S0 fOff outR) m := by
    have hm0 : Match env (initRo [0] [1056, 96]) m :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (hm0.withAlias ?_).withAlias ?_
    · rw [hb0, fWin]
      show reg m .rsp + reg m .rax = _
      rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc (reg m .rsp + reg m .rax),
        BitVec.add_right_neg, BitVec.add_zero]
    · rw [hb1]
      show reg m outR = reg m outR + BitVec.ofInt 64 0
      simp
  refine ProverX64V3Clmul.Pool.exec_at_ro hk hx hwf (fun l hl ↦ by cases hl) hpc hm
    fun st' hm' hpc' ↦ .done _ ⟨?_, ?_, ?_, fun r h1 h2 ↦ hm'.regs r _ (hr r h1 h2), fun a ↦ ?_, hm'.df⟩
  · simp only [PcOk] at hpc'
    rw [hpc', hlbl]
    have : f192Cond.eval env = !decide (32#64 + reg m .rax = 0#64) := by
      simp only [f192Cond, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact Bool.eq_iff_iff.mpr (by simp; rfl)
    rw [this]
    by_cases e : 32#64 + reg m .rax = 0#64 <;> simp [e]
  · rw [NativeRustcX64.reg, hm'.regs _ _ hax]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [NativeRustcX64.reg, hm'.regs _ _ hor]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · have hwW : ∀ w ∈ S.mem, w.r = 1 ∧ w.n = 8 ∧ w.off % 8 = 0 := fun w hw ↦
      ⟨(hwr w hw).1, (hwr w hw).2.1, (hwr w hw).2.2.1⟩
    by_cases hin : (a - reg m outR).toNat < 96
    · rw [ite_eq_left hin]
      set o := (a - reg m outR).toNat with ho
      have ha : a = reg m outR + BitVec.ofNat 64 o := by
        rw [ho, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      obtain ⟨v, hv, hq⟩ := hf (o / 8) (by omega)
      rw [ha, hm'.mem 1 _ 96 rfl o hin, memByte, show o = 8 * (o / 8) + o % 8 by omega,
        findWrite_aligned' (Nat.mod_lt _ (by decide)) hwW, hv]
      simp only [Option.map_some, Nat.zero_add]
      congr 1
      rw [← eval_qnorm (env := env) v, hq]
      show Sym.byteOf (env.load 0 _ 8) _ = _
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb0,
        show (8 * (o / 8) + o % 8) / 8 = o / 8 by omega, show (8 * (o / 8) + o % 8) % 8 = o % 8 by omega]
      rfl
    · rw [ite_eq_right hin]
      refine hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hin ?_
      obtain ⟨hr1, hn, -, hend⟩ := hwr w hw
      rw [hr1] at hb
      simp only [env, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega

/-- **The `F192` loop**: from RAX `-512`, the 64 elements written at `outR`. -/
theorem f192_loop {blk : List Directive} {off fOff : Nat} {outR : Reg64} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog off) (hok : f192Ok blk fOff outR lbl = true)
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf off) (hrsp : outR ≠ .rsp)
    (st : MachineState) (hpc : st.pc = Host.addrOf off) (hrax : reg st.data .rax = raxF 0)
    {B : BitVec 64} (hB : B = reg st.data .rsp + BitVec.ofNat 64 fOff - 512#64)
    (hwm : Mapped st.data.dmem B 1536) (hwn : NoWrap B 1536)
    (hom : Mapped st.data.dmem (reg st.data outR) 1536) (hon : NoWrap (reg st.data outR) 1536)
    (hap : Apart (reg st.data outR) 1536 B 1536) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (off + blk.length) ∧
      reg st'.data .rax = 0#64 ∧
      reg st'.data outR = reg st.data outR + 1536#64 ∧
      (∀ r, r ≠ .rax → r ≠ outR → reg st'.data r = reg st.data r) ∧
      (∀ a, st'.data.dmem.get? a = if (a - reg st.data outR).toNat < 1536
        then some (f192Byte st.data.dmem B (a - reg st.data outR).toNat)
        else st.data.dmem.get? a) ∧
      st'.data.df = st.data.df) st := by
  set m0 := st.data with hm0
  set O := reg m0 outR with hO
  let I : Nat → MachineState → Prop := fun t s ↦ ∃ j, t = 16 - j ∧ j < 16 ∧
    s.pc = Host.addrOf off ∧ reg s.data .rax = raxF j ∧
    reg s.data outR = O + BitVec.ofNat 64 (96 * j) ∧
    (∀ r, r ≠ .rax → r ≠ outR → reg s.data r = reg m0 r) ∧
    (∀ a, s.data.dmem.get? a = if (a - O).toNat < 96 * j
      then some (f192Byte m0.dmem B (a - O).toNat) else m0.dmem.get? a) ∧
    s.data.df = m0.df
  refine loop I (fun t s ⟨j, ht, hj, hpcs, hraxs, hos, hregs, hmem, hdf⟩ ↦ ?_)
    ⟨0, rfl, by omega, hpc, hrax, by simp [O, m0], fun _ _ _ ↦ rfl, fun a ↦ by simp [m0], rfl⟩
  -- The pass's windows.
  have hon' := hon
  unfold NoWrap at hon hwn
  unfold Apart at hap
  have hfw : fWin fOff s.data = B + BitVec.ofNat 64 (32 * j) := by
    rw [fWin, hregs .rsp (by decide) (Ne.symm hrsp), hraxs, hB, raxF]
    bv_omega
  have hfwN : (fWin fOff s.data).toNat = B.toNat + 32 * j := by
    rw [hfw, toNat_add_ofNat _ _ (by omega)]
  have hoN : (reg s.data outR).toNat = O.toNat + 96 * j := by
    rw [hos, toNat_add_ofNat _ _ (by omega)]
  -- Bytes outside the written part are the start's.
  have hkeep : ∀ a, ¬ (a - O).toNat < 96 * j → s.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦ by
    rw [hmem a, ite_eq_right ha]
  have hwB : ∀ i < 1536, s.data.dmem.get? (B + BitVec.ofNat 64 i) = m0.dmem.get? (B + BitVec.ofNat 64 i) :=
    fun i hi ↦ hkeep _ (by
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
      omega)
  refine (f192_iter hk hok hlbl s hpcs ?_ ?_ ?_ ?_ ?_).mono
    fun s' ⟨hpc', hrax', hor', hregs', hmem', hdf'⟩ ↦ ?_
  · intro i hi
    rw [hfw, BitVec.add_assoc, ← BitVec.ofNat_add, hwB _ (by omega)]
    exact hwm _ (by omega)
  · unfold NoWrap; omega
  · intro i hi
    rw [hos, BitVec.add_assoc, ← BitVec.ofNat_add, hmem]
    split
    · rfl
    · exact hom _ (by omega)
  · unfold NoWrap; omega
  · unfold Apart; omega
  -- After the pass.
  have hmem1 : ∀ a, s'.data.dmem.get? a = if (a - O).toNat < 96 * (j + 1)
      then some (f192Byte m0.dmem B (a - O).toNat) else m0.dmem.get? a := by
    intro a
    rw [hmem' a]
    have hsub : (a - reg s.data outR).toNat = ((a - O).toNat + (2 ^ 64 - 96 * j)) % 2 ^ 64 := by
      rw [hos, BitVec.toNat_sub, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)]
      omega
    by_cases hin : (a - reg s.data outR).toNat < 96
    · rw [ite_eq_left hin]
      have hlo : 96 * j ≤ (a - O).toNat ∧ (a - O).toNat < 96 * (j + 1) := by omega
      rw [ite_eq_left hlo.2]
      congr 1
      have ho : (a - reg s.data outR).toNat = (a - O).toNat - 96 * j := by omega
      rw [ho, f192Byte, hfw, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hw : ∀ i < 8, s.data.dmem.get? (B + BitVec.ofNat 64 (32 * j +
          f192Off (((a - O).toNat - 96 * j) / 8)) + BitVec.ofNat 64 i) =
          m0.dmem.get? (B + BitVec.ofNat 64 (32 * j +
            f192Off (((a - O).toNat - 96 * j) / 8)) + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hwB _ (by unfold f192Off; omega)
      rw [ProverAsm.Runtime.wordOf_congr hw]
      unfold f192Off
      rw [show 32 * j + (512 * (((a - O).toNat - 96 * j) / 8 % 3) + 8 * (((a - O).toNat - 96 * j) / 8 / 3))
          = 512 * ((a - O).toNat % 24 / 8) + 8 * ((a - O).toNat / 24) by omega,
        show ((a - O).toNat - 96 * j) % 8 = (a - O).toNat % 8 by omega]
    · rw [ite_eq_right hin, hmem a]
      have : ¬ (96 * j ≤ (a - O).toNat ∧ (a - O).toNat < 96 * (j + 1)) := by omega
      split_ifs <;> first | rfl | omega
  have hregs1 : ∀ r, r ≠ .rax → r ≠ outR → reg s'.data r = reg m0 r := fun r h1 h2 ↦
    (hregs' r h1 h2).trans (hregs r h1 h2)
  have hrax1 : reg s'.data .rax = raxF (j + 1) := by
    rw [hrax', hraxs, raxF, raxF]; bv_omega
  have hor1 : reg s'.data outR = O + BitVec.ofNat 64 (96 * (j + 1)) := by
    rw [hor', hos]; bv_omega
  have hend : 32#64 + reg s.data .rax = 0#64 ↔ j + 1 = 16 := by
    rw [hraxs, raxF]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_add, BitVec.toNat_sub] at this
      omega
    · intro h
      have : j = 15 := by omega
      subst this
      decide
  by_cases h16 : j + 1 = 16
  · refine .inl ⟨by rw [hpc', ite_eq_left (hend.mpr h16)], by rw [hrax1, h16]; decide,
      by rw [hor1, h16], hregs1, fun a ↦ by rw [hmem1, h16], hdf'.trans hdf⟩
  · exact .inr ⟨t - 1, by omega, j + 1, by omega, by omega,
      by rw [hpc', ite_eq_right (fun e ↦ h16 (hend.mp e))], hrax1, hor1, hregs1, hmem1, hdf'.trans hdf⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
