module

public import NativeRustcVmX64.Layout.PlacementsOf.Loop1
public import NativeRustcVmX64.Arrays.Common

/-!
# `placements_of` on x86-64: a turn of the first loop (`b4` to `b10`)

From the head (`I1 m0 p p`, `p` even) `b5` tests column `p`'s virtual-column byte; a stacked column
is appended (`b6` room, `b7`; `append`), a virtual one skipped (`I1.skip`). `b8` to `b10` do the
same for column `p + 1`, and `b4` moves on to the next pair or out of the loop (`l1`, `loop1`).
-/
namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)
open NativeRustcVm.Layout.PlacementsOf

public section

section
variable [Labels] {m0 : MachineData}

/-- **A byte of `KECCAK_VIRTUAL`** at `RBP + I`: the environment of `tabS i o`. -/
theorem tab_run (hF : Facts m0) {d : MachineData} (hb : B m0 8 d) {i : Reg64} {c j : Nat} {o : Int}
    (ho : o = j)
    (hr : reg d .rbp = rodataAddr .keccakVirtual) (hc : c < lit% columnCountW) (hi : (reg d i).toNat = c + j) :
    let env := Env.ofMachine d [(rodataAddr .keccakVirtual + BitVec.ofNat 64 c, 1)] (fun _ ↦ 0) 0
    env.WF ∧ Match env (tabS i o) d ∧
      ((Sym.load 0 0 1).eval env).toNat = (if virtualF c then (1 : UInt8) else 0).toNat := by
  intro env
  have hnw := hF.rod.noWrap .keccakVirtual
  rw [length_virtual] at hnw
  unfold NativeRustcVm.NoWrap at hnw
  have hget := rod_get hF hb .keccakVirtual (i := c) (by rw [length_virtual]; exact hc)
  rw [virtual_get hc] at hget
  refine ⟨Env.wf_of ⟨⟨fun t ht ↦ by
      obtain rfl : t = 0 := by have : t < 1 := ht; omega
      show (d.dmem.get? (rodataAddr .keccakVirtual + BitVec.ofNat 64 c + BitVec.ofNat 64 0)).isSome =
        true
      rw [NativeRustcVm.addr_add_zero, hget]; rfl, by
      show (rodataAddr .keccakVirtual + BitVec.ofNat 64 c).toNat + 1 ≤ 2 ^ 64
      rw [show rodataAddr .keccakVirtual + BitVec.ofNat 64 c = off (rodataAddr .keccakVirtual) c from
        rfl, toNat_off (by omega)]
      omega⟩, trivial⟩
    (List.pairwise_singleton _ _), match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨?_, trivial⟩, ?_⟩
  · show reg d i + reg d .rbp = rodataAddr .keccakVirtual + BitVec.ofNat 64 c +
      BitVec.ofInt 64 o
    rw [hr, ho, BitVec.ofInt_natCast, show reg d i = BitVec.ofNat 64 (c + j) by
      rw [← hi, BitVec.ofNat_toNat, BitVec.setWidth_eq], BitVec.ofNat_add, BitVec.add_comm,
      BitVec.add_assoc]
  · show (env.load 0 0 1).toNat = _
    exact load_byte (by
      show d.dmem.get? (rodataAddr .keccakVirtual + BitVec.ofNat 64 c + BitVec.ofNat 64 0) = _
      rw [NativeRustcVm.addr_add_zero]; exact hget)

/-- The virtual byte compared with `0`. -/
theorem virt_eq {env : Env} {a : Sym} {c : Nat}
    (hv : (a.eval env).toNat = (if virtualF c then (1 : UInt8) else 0).toNat) :
    (SBool.cmp .eq .W8 a (.lit 0)).eval env = !virtualF c := by
  show CmpOp.apply .eq .W8 (a.eval env) (BitVec.ofNat 64 0) = _
  rw [eq8 hv (UInt8.toNat_lt _)]
  cases virtualF c <;> rfl

end

variable [Host] {k : Nat} {m0 : MachineData}

/-- **The column appended** by `b7` or `b10`, at `kappas[c]` with RCX `c + j`. -/
theorem append (hF : Facts m0) {c p j : Nat} (hc : c < lit% columnCountW) (hcp : c < p + 2)
    (hblk : isBlockF c = true) {st : MachineState} (hI : I1 m0 c p st.data)
    (hcx : (reg st.data .rcx).toNat = c + j) {ds : List Directive} {Sy1 : SState} {x : Exit}
    {v : Sym} {kc : Nat} {Q : MachineState → Prop} (hk : ds.IsInfixAt Host.prog kc) {o : Int}
    (ho : o = (8 * j : Nat)) (hx : exec ds (colS o) = some (Sy1, x)) (hret : ∀ l, x ≠ .call l)
    (hpc : st.pc = Host.addrOf kc) (hok : AOk slots Sy1 = true)
    (hw0 : ∀ w ∈ Sy1.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ lit% (8 * stackedCount) ≤ w.off ∧ w.off + w.n ≤ 776))
    (hwa : ∀ t < 8, findWrite 0 (lit% (8 * stackedCount) + t) Sy1.mem = some (v, t))
    (hwb : ∀ t < 8, findWrite 0 t Sy1.mem = some (.load 1 0 8, t))
    (h14 : Sy1.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)))
    (hK : Keeps Sy1 [.rcx, .rax, .rbx, .rbp, .r12, .r15] = true)
    (hv : ∀ env : Env, env.regs .rcx = reg st.data .rcx → (v.eval env).toNat = c)
    (cont : ∀ st' env, PcOk env x (Host.addrOf (kc + ds.length)) st' → I1 m0 (c + 1) p st'.data →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hb := hI.b
  have hrsp := hF.rsp
  set q0 := (below c).length with hq0
  have hjlt : q0 < lit% stackedCount := below_length_lt hc hblk
  have hpt := hF.part (o := 16 + 8 * q0) (l := 776) hb (by omega)
  have hkr : NativeRustcVm.Mapped m0.dmem (kk m0 + BitVec.ofNat 64 (8 * c)) 8 :=
    mapped_off (N := lit% kappasBytes) hF.kr.1 (by omega)
  have hkn : (kk m0).toNat + lit% kappasBytes ≤ 2 ^ 64 := hF.kr.2
  have hknw : NativeRustcVm.NoWrap (kk m0 + BitVec.ofNat 64 (8 * c)) 8 := by
    unfold NativeRustcVm.NoWrap; rw [toNat_off (by omega)]; omega
  have hko : NativeRustcVm.Apart (off (fb m0) (16 + 8 * q0)) 776
      (kk m0 + BitVec.ofNat 64 (8 * c)) 8 := by
    have := hF.part_apart_off (o := 16 + 8 * q0) (l := 776) (by omega) hF.ko
    unfold NativeRustcVm.Apart at this ⊢
    rw [kappasBytes_eq, hF.off_toNat (by omega)] at this
    rw [hF.off_toNat (by omega), toNat_off (by omega)]
    omega
  let env := Env.ofMachine st.data [(off (fb m0) (16 + 8 * q0), 776),
    (kk m0 + BitVec.ofNat 64 (8 * c), 8)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨hpt.1, hpt.2⟩, ⟨Mapped.keeps hkr hb.fr.kept, hknw⟩, trivial⟩
    (List.pairwise_pair.mpr hko)
  have hm : Match env (colS o) st.data := by
    rw [ho]
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show (idx .rsp .r14).eval env = _
      rw [idx_eval]
      show reg st.data .rsp + BitVec.ofNat 64 (8 * (reg st.data .r14).toNat) =
        off (fb m0) (16 + 8 * q0) + BitVec.ofInt 64 (-8)
      rw [show reg st.data .rsp = _ from hb.fr.sp, hI.r14, add_negative_offset _ (-8) 8 rfl,
        off_sub _ (by omega) (by rw [hF.fb_toNat]; omega), off_add,
        show 16 + 8 * q0 - 8 = 8 + 8 * q0 by omega]
    · show (idx .r12 .rcx).eval env = _
      rw [idx_eval]
      show reg st.data .r12 + BitVec.ofNat 64 (8 * (reg st.data .rcx).toNat) =
        kk m0 + BitVec.ofNat 64 (8 * c) + BitVec.ofInt 64 (8 * j : Nat)
      rw [hI.r12, hcx, BitVec.ofInt_natCast, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  refine exec_at hk hx hwf (fun l h ↦ absurd h (hret l)) hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hok' := hok
  simp only [AOk, Bool.and_eq_true] at hok'
  have hw1 : ∀ q, Written env Sy1 q →
      ∃ x, (x < 8 ∨ lit% (8 * stackedCount) ≤ x ∧ x < 776) ∧ q = off (off (fb m0) (16 + 8 * q0)) x :=
    fun q h ↦ by
      obtain ⟨w, hw, b, sz, hb', x, hx1, hx2, rfl⟩ := written_off hwf h
      obtain ⟨hr0, hwo⟩ := hw0 w hw
      rw [hr0] at hb'
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨x, by omega, rfl⟩
  have hb1 : B m0 8 st1.data := hb.of_written hF.stack (by decide) hwf hm1 hok (L := 4384)
    (by decide) slots_ge slots_le fun q h ↦ by
      obtain ⟨x, hx, rfl⟩ := hw1 q h
      have hx' : x < 776 := by omega
      rw [off_off]
      exact Or.inr (hF.part_low (o := 16 + 8 * q0 + x) (l := 1) (by omega)
        (inRange_off_self (b := off (fb m0) (16 + 8 * q0 + x)) (N := 1) (j := 0) (by omega)
          (by omega) |> fun h ↦ by rwa [off_zero] at h))
  -- the new words
  have new1 : WordAt st1.data.dmem (off (fb m0) (784 + 8 * q0)) c.toUInt64 := by
    have := wordAt_write hm1 (r := 0) (o := lit% (8 * stackedCount)) rfl (by omega) hwa
    rwa [off_off, show 16 + 8 * q0 + lit% (8 * stackedCount) = 784 + 8 * q0 by omega, u64_of (hv env rfl)] at this
  have new2 : WordAt st1.data.dmem (off (fb m0) (16 + 8 * q0)) (κ m0 c).toUInt64 := by
    have := wordAt_write hm1 (r := 0) (o := 0) rfl (by omega) (fun t ht ↦ by simpa using hwb t ht)
    rw [off_zero] at this
    convert this using 1
    show (κ m0 c).toUInt64 = UInt64.ofBitVec (env.load 1 0 8)
    rw [Arrays.load8_eq]
    show _ = UInt64.ofBitVec (wordOf st.data.dmem (kk m0 + BitVec.ofNat 64 (8 * c) +
      BitVec.ofNat 64 0)).toBitVec
    rw [NativeRustcVm.addr_add_zero, UInt64.ofBitVec_toBitVec, kap_same hF hb hc, κ_eq m0 hc,
      toUInt64_toNat']
  -- the old words, kept
  have keep : ∀ {o : Nat} {v : UInt64}, (o + 8 ≤ 16 + 8 * q0 ∨
      (24 + 8 * q0 ≤ o ∧ o + 8 ≤ 784 + 8 * q0)) → o < 4384 →
      WordAt st.data.dmem (off (fb m0) o) v → WordAt st1.data.dmem (off (fb m0) o) v := by
    intro o v ho ho' h
    refine bytesAt_congr h fun i hi ↦ ?_
    have hi8 : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
    rw [off_add]
    refine hm1.get?_mem0 hwf fun hw ↦ ?_
    obtain ⟨x, hx, he⟩ := hw1 _ hw
    rw [off_off] at he
    have := off_inj (b := fb m0) (N := 4440) hF.fnw (by omega) (by omega) he
    omega
  have hbl : below (c + 1) = below c ++ [c] := by rw [below_succ, hblk]; rfl
  have hK' := fun r (hr : r ∈ [Reg64.rcx, .rax, .rbx, .rbp, .r12, .r15]) ↦ kreg hm1 hK hr
  refine cont st1 env hpc1 ⟨hb1, by omega, by have := hI.pc; omega, by omega, hI.even,
    by rw [hK' .rcx (by simp)]; exact hI.rcx, by rw [hK' .rax (by simp)]; exact hI.rax, ?_,
    (hK' .rbx (by simp)).trans hI.rbx, (hK' .rbp (by simp)).trans hI.rbp,
    (hK' .r12 (by simp)).trans hI.r12, (hK' .r15 (by simp)).trans hI.r15,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · show (st1.data.regs.get64 .r14).toNat = _
    rw [hm1.regs .r14 _ h14, hbl, List.length_append, ← hq0]
    show (BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hI.r14, BitVec.toNat_ofNat]
    simp only [List.length_singleton]
    omega
  · simp only [hbl, List.length_append, List.length_singleton] at hq
    rcases Nat.lt_or_ge q q0 with hq' | hq'
    · rw [show (below (c + 1))[q] = (below c)[q] by
        simp only [hbl]; exact List.getElem_append_left hq']
      exact keep (.inr ⟨by omega, by omega⟩) (by omega) (hI.cols q hq')
    · obtain rfl : q = q0 := by omega
      rw [show (below (c + 1))[q0] = c by
        simp only [hbl, hq0]; exact List.getElem_concat_length rfl _]
      exact new1
  · simp only [hbl, List.length_append, List.length_singleton] at hq
    rcases Nat.lt_or_ge q q0 with hq' | hq'
    · rw [show (below (c + 1))[q] = (below c)[q] by
        simp only [hbl]; exact List.getElem_append_left hq']
      exact keep (.inl (by omega)) (by omega) (hI.sizes q hq')
    · obtain rfl : q = q0 := by omega
      rw [show (below (c + 1))[q0] = c by
        simp only [hbl, hq0]; exact List.getElem_concat_length rfl _]
      exact new2



omit [Host] in
/-- `x - 1` as `x + (2 ^ 64 - 1)`. -/
theorem addM1_eval {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)).toNat = x.toNat - 1 := by
  have e : BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615) = x - 1#64 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

/-- **The first column of a pair** (`b5` to `b7`), to `b8`. -/
theorem turn1a (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b5Offset)) (hI : I1 m0 c c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b8Offset) ∧ I1 m0 (c + 1) c s.data)
      st := by
  -- `b5`: the virtual byte
  obtain ⟨hwf5, hm5, hv5⟩ := tab_run hF hI.b (i := .rcx) (j := 1) (o := 1) rfl hI.rbp hc hI.rcx
  obtain ⟨hok5, hmem5, hK5⟩ := ok_b5
  refine stepR (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b5 nofun hpc hI.b hwf5 hm5
    hok5 hmem5 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hI1 : I1 m0 c c st1.data := hI.of hb1 hd1 fun r hr ↦ kreg hm1 hK5 hr
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := virtualF c = true) hpc1 (by
    rw [SBool.eval, virt_eq hv5]; simp)
  by_cases ho : virtualF c = true
  · exact .done _ ⟨(hy ho).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_5_at),
      hI1.skip hc (by omega) (by rw [isBlockF_eq c]; simp [ho])⟩
  have hblk : isBlockF c = true := by rw [isBlockF_eq c]; simp [ho]
  -- `b6`: room
  obtain ⟨hok6, hmem6, hK6⟩ := ok_b6
  refine step0 hF (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b6 nofun
    (hno ho) hb1 hok6 hmem6 fun st2 hm2 hpc2 hb2 hd2 ↦ ?_
  have hI2 : I1 m0 c c st2.data := hI1.of hb2 hd2 fun r hr ↦ kreg hm2 hK6 hr
  have hn := below_length_lt hc hblk
  simp only [PcOk] at hpc2
  obtain ⟨-, hno2⟩ := pc_of (P := ¬ (below c).length < lit% stackedCount) hpc2 (by
    rw [SBool.eval, ult_eval, decide_not]
    have e : ((Sym.reg .r14).eval (frameEnv m0 st1.data 4432 [] (fun _ ↦ 0) 0)).toNat =
      (below c).length := hI1.r14
    rw [e]; rfl)
  -- `b7`: appended
  obtain ⟨hok7, hw0, hwa, hwb, h14, hK7⟩ := ok_b7
  refine append hF (j := 1) hc (by omega) hblk hI2 hI2.rcx
    (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) (o := 8) rfl exit_b7 (by simp) (hno2 (by omega)) hok7 hw0 hwa
    hwb h14 hK7 (fun env he ↦ ?_) fun st3 env hpc3 hI3 ↦ .done _ ⟨hpc3.trans rfl, hI3⟩
  show (BinOp.apply .add .W64 (env.regs .rcx) (BitVec.ofNat 64 18446744073709551615)).toNat = c
  have h1 : (env.regs .rcx).toNat = c + 1 := by rw [he]; exact hI2.rcx
  rw [addM1_eval (by omega), h1, Nat.add_sub_cancel]

/-- **The second column of a pair** (`b8` to `b10`), to `b4`. -/
theorem turn1b (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c + 1 < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b8Offset)) (hI : I1 m0 (c + 1) c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b4Offset) ∧ I1 m0 (c + 2) c s.data)
      st := by
  -- `b8`: the virtual byte
  obtain ⟨hwf8, hm8, hv8⟩ := tab_run hF hI.b (i := .rcx) (j := 0) (o := 0) rfl hI.rbp hc hI.rcx
  obtain ⟨hok8, hmem8, hK8⟩ := ok_b8
  refine stepR (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b8 nofun hpc hI.b hwf8 hm8
    hok8 hmem8 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hI1 : I1 m0 (c + 1) c st1.data := hI.of hb1 hd1 fun r hr ↦ kreg hm1 hK8 hr
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := virtualF (c + 1) = true) hpc1 (by
    rw [SBool.eval, virt_eq hv8]; simp)
  by_cases ho : virtualF (c + 1) = true
  · exact .done _ ⟨(hy ho).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_1_at),
      hI1.skip hc (by omega) (by rw [isBlockF_eq (c + 1)]; simp [ho])⟩
  have hblk : isBlockF (c + 1) = true := by rw [isBlockF_eq (c + 1)]; simp [ho]
  -- `b9`: room
  obtain ⟨hok9, hmem9, hK9⟩ := ok_b9
  refine step0 hF (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b9 nofun
    (hno ho) hb1 hok9 hmem9 fun st2 hm2 hpc2 hb2 hd2 ↦ ?_
  have hI2 : I1 m0 (c + 1) c st2.data := hI1.of hb2 hd2 fun r hr ↦ kreg hm2 hK9 hr
  have hn := below_length_lt hc hblk
  simp only [PcOk] at hpc2
  obtain ⟨-, hno2⟩ := pc_of (P := 95 < (below (c + 1)).length) hpc2 (by
    have e : ((Sym.reg .r14).eval (frameEnv m0 st1.data 4432 [] (fun _ ↦ 0) 0)).toNat =
      (below (c + 1)).length := hI1.r14
    have e105 : ((Sym.lit 95).eval (frameEnv m0 st1.data 4432 [] (fun _ ↦ 0) 0)).toNat = 95 := rfl
    simp only [SBool.eval]
    rw [show CmpOp.apply .ult .W64 ((Sym.reg .r14).eval _) ((Sym.lit 95).eval _) =
        decide ((below (c + 1)).length < 95) from
        (ult_eval _ (.reg .r14) (.lit 95)).trans (by rw [e, e105]),
      show CmpOp.apply .eq .W64 ((Sym.reg .r14).eval _) ((Sym.lit 95).eval _) =
        decide ((below (c + 1)).length = 95) from
        (eq_eval _ (.reg .r14) (.lit 95)).trans (by rw [e, e105]),
      Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega)
  -- `b10`: appended
  obtain ⟨hok10, hw0, hwa, hwb, h14, hK10⟩ := ok_b10
  have hcx : (reg st2.data .rcx).toNat = c + 1 + 0 := hI2.rcx
  refine append hF (j := 0) hc (by omega) hblk hI2 hcx
    (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) (o := 0) rfl exit_b10 (by simp) (hno2 (by omega)) hok10 hw0
    hwa hwb h14 hK10 (fun env he ↦ ?_) fun st3 env hpc3 hI3 ↦
      .done _ ⟨hpc3.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_1_at), hI3⟩
  show (env.regs .rcx).toNat = c + 1
  rw [he]; exact hcx

omit [Host] in
/-- `x - 16` as `x + (2 ^ 64 - 16)`. -/
theorem addM16_eval {x : BitVec 64} (h : 16 ≤ x.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) x).toNat = x.toNat - 16 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  rw [show (BitVec.ofNat 64 18446744073709551600).toNat = 18446744073709551600 from rfl]
  have := x.isLt
  omega

/-- **`b4`**: on to the next pair, or out of the loop. -/
theorem l1 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b4Offset)) (hI : I1 m0 (c + 2) c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (c + 2 < lit% columnCountW ∧ s.pc =
      Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b5Offset) ∧
      I1 m0 (c + 2) (c + 2) s.data) ∨ (c + 2 = lit% columnCountW ∧ s.pc =
        Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b11Offset) ∧
      I1 m0 lit% columnCountW lit% columnCountW s.data)) st := by
  obtain ⟨hok, hmem, hcx, hax, hK⟩ := ok_b4
  refine step0 hF (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b4 nofun hpc hI.b hok hmem
    fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hK' := fun r (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15]) ↦ kreg hm1 hK hr
  have he := hI.even
  have hle := hI.le
  have vax : ((Sym.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)).eval
      (frameEnv m0 st.data 4432 [] (fun _ ↦ 0) 0)).toNat = lit% kappasBytes - 8 * (c + 2) := by
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (reg st.data .rax)).toNat = _
    rw [addM16_eval (by rw [hI.rax]; omega), hI.rax]; omega
  have hI1 : I1 m0 (c + 2) (c + 2) st1.data :=
    ⟨hb1, hI.le, le_rfl, by omega, by omega, by
      show (st1.data.regs.get64 .rcx).toNat = _
      rw [hm1.regs .rcx _ hcx]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st.data .rcx)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hI.rcx, BitVec.toNat_ofNat]
      omega, by
      show (st1.data.regs.get64 .rax).toNat = _
      rw [hm1.regs .rax _ hax]; exact vax,
      by rw [hK' .r14 (by simp)]; exact hI.r14, (hK' .rbx (by simp)).trans hI.rbx,
      (hK' .rbp (by simp)).trans hI.rbp, (hK' .r12 (by simp)).trans hI.r12,
      (hK' .r15 (by simp)).trans hI.r15, by rw [hd1]; exact hI.cols, by rw [hd1]; exact hI.sizes⟩
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := lit% kappasBytes - 8 * (c + 2) = 0) hpc1 (by
    rw [eq_eval, vax]; rfl)
  by_cases hl : c + 2 = lit% columnCountW
  · refine .done _ (.inr ⟨hl, (hy (by omega)).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_9_at), ?_⟩)
    rw [← hl]; exact hI1
  · exact .done _ (.inl ⟨by omega, hno (by omega), hI1⟩)

/-- **The first loop**, from the head at column `c` to `b11` with every column seen. -/
theorem loop1 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b5Offset)) (hI : I1 m0 c c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b11Offset) ∧
      I1 m0 lit% columnCountW lit% columnCountW s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ c, c < lit% columnCountW ∧ lit% columnCountW - c = n ∧ s.pc =
    Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b5Offset) ∧
      I1 m0 c c s.data) (fun n s ⟨c, hc, hn, hpc, hI⟩ ↦ ?_) ⟨c, hc, rfl, hpc, hI⟩
  have hc1 : c + 1 < lit% columnCountW := by have := hI.even; omega
  refine Eventually.bind (turn1a hp hF hc hpc hI) fun s ⟨hpc', hI'⟩ ↦ ?_
  refine Eventually.bind (turn1b hp hF hc1 hpc' hI') fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  refine Eventually.mono (l1 hp hF hc hpc2 hI2) fun s' h ↦ ?_
  rcases h with ⟨hlt, hpc'', hI''⟩ | ⟨-, hpc'', hI''⟩
  · exact Or.inr ⟨lit% columnCountW - (c + 2), by omega, c + 2, hlt, rfl, hpc'', hI''⟩
  · exact Or.inl ⟨hpc'', hI''⟩

end

end NativeRustcVmX64.Layout.PlacementsOf
