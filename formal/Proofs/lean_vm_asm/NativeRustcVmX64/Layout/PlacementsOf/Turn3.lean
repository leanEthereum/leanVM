module

public import NativeRustcVmX64.Layout.PlacementsOf.Store

/-!
# `placements_of` on x86-64: a turn of the third loop (`b22` to `b29`)

From the head (`I3 m0 c c`, `c` even) `b24` tests column `c`'s virtual-column byte: a virtual column
has no placement (`b25`), a stacked column its offset from `offsets` (`b27`, `loadPair`). `b28`
stores it and tests column `c + 1`'s byte, loaded by `b22` or zeroed by `b29`, stored by `b23`.
-/
namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf)
open NativeRustcVm.Layout.PlacementsOf

public section

theorem shl_eval (x y : BitVec 64) {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (hb : b < 64)
    (hlt : a * 2 ^ b < 2 ^ 64) : (BinOp.apply .shl .W64 x y).toNat = a * 2 ^ b := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
  have hs : (low .W8 y).toNat &&& 63 = b := by
    rw [toNat_low, Nat.mod_eq_of_lt (by simp [Width.bits]; omega), hy]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)
  rw [hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hx]
  exact Nat.mod_eq_of_lt hlt

theorem addC_eval [Labels] (env : Env) (a b : Sym) :
    (SBool.cmp .addC .W64 a b).eval env =
      decide (2 ^ 64 ≤ (a.eval env).toNat + (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.unsigned]
  have ha := (a.eval env).isLt
  have hb := (b.eval env).isLt
  have h2 : (a.eval env + b.eval env).toNat = ((a.eval env).toNat + (b.eval env).toNat) % 2 ^ 64 :=
    BitVec.toNat_add _ _
  rw [h2, Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq]
  constructor
  · intro h; omega
  · intro h; omega

variable [Host] {k : Nat} {m0 : MachineData}

omit [Host] in
/-- A virtual column's words, zeroed. -/
theorem ready_virtual {d : Nat} {s : MachineData} (ho : virtualF d = true)
    (h : (reg s .rsi).toNat = 0) : Ready3 m0 d s := by
  refine ⟨by rw [plF_virtual ho]; exact h, fun p hp ↦ ?_, fun p hp ↦ ?_⟩ <;>
    (rw [plF_virtual ho] at hp; cases hp)

/-- **A stacked column's words loaded** (`b22`, `b27`): column `d`, RAX `d + j`. -/
theorem loadPair (hF : Facts m0) {c n d j : Nat} (hj : j ≤ 1) (hd : d < lit% columnCountW) (ho : virtualF d = false)
    {st : MachineState} (hI : I3 m0 c n st.data) (hax : (reg st.data .rax).toNat = d + j)
    {ds : List Directive} {Sy1 : SState} {x : Exit} {kc : Nat} {Q : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog kc) {o o' : Int} (hoo : o = (8 * j : Nat)) (ho' : o' = 8 + 8 * j - 2320)
    (hx : exec ds (ldS o o') = some (Sy1, x)) (hret : ∀ l, x ≠ .call l)
    (hpc : st.pc = Host.addrOf kc) (hok : AOk slots Sy1 = true) (hmem : Sy1.mem = [])
    (hrsi : Sy1.reg .rsi = some (.lit 1)) (hrcx : Sy1.reg .rcx = some (.load 0 0 8))
    (hrdx : Sy1.reg .rdx = some (.load 1 0 8)) (hK : Keeps Sy1 (.rax :: cs) = true)
    (cont : ∀ st' env, PcOk env x (Host.addrOf (kc + ds.length)) st' → I3 m0 c n st'.data →
      Ready3 m0 d st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hκ := hF.κ_le hd
  have hb := hI.b
  have hkr : NativeRustcVm.Mapped m0.dmem (kk m0 + BitVec.ofNat 64 (8 * d)) 8 :=
    mapped_off (N := lit% kappasBytes) hF.kr.1 (by omega)
  have hkn : (kk m0).toNat + lit% kappasBytes ≤ 2 ^ 64 := hF.kr.2
  have hknw : NativeRustcVm.NoWrap (kk m0 + BitVec.ofNat 64 (8 * d)) 8 := by
    unfold NativeRustcVm.NoWrap; rw [toNat_off (by omega)]; omega
  have p1 := hF.part (o := 2320 + 8 * d) (l := 8) hb (by omega)
  have hko : NativeRustcVm.Apart (kk m0 + BitVec.ofNat 64 (8 * d)) 8
      (off (fb m0) (2320 + 8 * d)) 8 := by
    have := hF.part_apart_off (o := 2320 + 8 * d) (l := 8) (by omega) hF.ko
    unfold NativeRustcVm.Apart at this ⊢
    rw [kappasBytes_eq, hF.off_toNat (by omega)] at this
    rw [hF.off_toNat (by omega), toNat_off (by omega)]
    omega
  let env := Env.ofMachine st.data [(kk m0 + BitVec.ofNat 64 (8 * d), 8),
    (off (fb m0) (2320 + 8 * d), 8)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨Mapped.keeps hkr hb.fr.kept, hknw⟩, ⟨p1.1, p1.2⟩, trivial⟩
    (List.pairwise_pair.mpr hko)
  have hm : Match env (ldS o o') st.data := by
    rw [hoo]
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show (idx .r12 .rax).eval env = _
      rw [idx_eval]
      show reg st.data .r12 + BitVec.ofNat 64 (8 * (reg st.data .rax).toNat) =
        kk m0 + BitVec.ofNat 64 (8 * d) + BitVec.ofInt 64 (8 * j : Nat)
      rw [hI.r12, hax, BitVec.ofInt_natCast, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    · show (idx .rsp .rax).eval env = _
      rw [idx_eval]
      show reg st.data .rsp + BitVec.ofNat 64 (8 * (reg st.data .rax).toNat) =
        off (fb m0) (2320 + 8 * d) + BitVec.ofInt 64 o'
      rw [show reg st.data .rsp = _ from hb.fr.sp, hax,
        add_negative_offset _ o' (2320 - (8 + 8 * j)) (by omega), off_sub _ (by omega)
          (by rw [hF.fb_toNat]; have := hF.rsp; omega), off_add,
        show 2320 + 8 * d - (2320 - (8 + 8 * j)) = 8 + 8 * (d + j) by omega]
  have hblk : d ∈ blockList := mem_blockList hd ho
  refine exec_at hk hx hwf (fun l h ↦ absurd h (hret l)) hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hb1 := hb.of_read' hwf hm1 hok hmem
  have hd1 := hm1.dmem_eq hwf hmem
  have hcx : (reg st1.data .rcx).toNat = κ m0 d := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [hm1.regs .rcx _ hrcx]
    show (env.load 0 0 8).toNat = _
    rw [Arrays.load8_eq]
    show (wordOf st.data.dmem (kk m0 + BitVec.ofNat 64 (8 * d) + BitVec.ofNat 64 0)).toNat = _
    rw [NativeRustcVm.addr_add_zero, kap_same hF hb hd, κ_eq m0 hd]
  have hsum := hF.sumF_le' (keyF (κ m0) d)
  have hdx : (reg st1.data .rdx).toNat = sumF (κ m0) (keyF (κ m0) d) := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm1.regs .rdx _ hrdx]
    have hld : (Sym.load 1 0 8).eval env = (sumF (κ m0) (keyF (κ m0) d)).toUInt64.toBitVec :=
      load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hI.offs d hblk)
    rw [hld, UInt64.toNat_toBitVec, toNat_toUInt64 (by omega)]
  refine cont st1 env hpc1 (hI.of hb1 hd1 fun r hr ↦ kreg hm1 hK hr) ⟨?_, ?_, ?_⟩
  · rw [plF_block ho]
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm1.regs .rsi _ hrsi]; rfl
  · intro p hp'
    rw [plF_block ho] at hp'
    cases hp'
    exact hcx
  · intro p hp'
    rw [plF_block ho] at hp'
    cases hp'
    dsimp only
    exact hdx

/-- **Column `c`'s words** (`b24`, then `b25` or `b27`), to `b28`. -/
theorem pick0 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b24Offset)) (hI : I3 m0 c c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b28Offset) ∧
      I3 m0 c c s.data ∧ Ready3 m0 c s.data) st := by
  obtain ⟨hwf5, hm5, hv5⟩ := tab_run hF hI.b (i := .rax) (j := 1) (o := 1) rfl hI.rbp hc hI.rax
  obtain ⟨hok5, hmem5, hK5⟩ := ok_b24
  refine stepR (b24_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b24 nofun hpc hI.b hwf5 hm5
    hok5 hmem5 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hI1 : I3 m0 c c st1.data := hI.of hb1 hd1 fun r hr ↦ kreg hm1 hK5 hr
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := virtualF c = false) hpc1 (by
    rw [virt_eq hv5]; cases virtualF c <;> rfl)
  by_cases ho : virtualF c = true
  · obtain ⟨hok, hmem, hsi, -, -, hK⟩ := ok_b25
    refine step0 hF (b25_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b25 nofun
      ((hno (by simp [ho])).trans rfl) hb1 hok hmem fun st2 hm2 hpc2 hb2 hd2 ↦ .done _
        ⟨hpc2.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_21_at),
          hI1.of hb2 hd2 fun r hr ↦ kreg hm2 hK hr, ready_virtual ho (by
            show (st2.data.regs.get64 .rsi).toNat = _
            rw [hm2.regs .rsi _ hsi]; rfl)⟩
  have ho' : virtualF c = false := by simpa using ho
  obtain ⟨hok, hmem, hsi, hcx, hdx, hK⟩ := ok_b27
  refine loadPair hF (j := 1) le_rfl hc ho' hI1 hI1.rax (b27_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (o := 8) (o' := -2304) rfl (by rfl) exit_b27 (by simp) ((hy ho').trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_20_at))
    hok hmem hsi hcx hdx hK fun st2 env hpc2 hI2 hR ↦ .done _ ⟨hpc2.trans rfl, hI2, hR⟩

/-- **`b28`**: column `c` stored, column `c + 1`'s words, to `b23`. -/
theorem pick1 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c + 1 < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b28Offset)) (hI : I3 m0 c c st.data)
    (hR : Ready3 m0 c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b23Offset) ∧
      I3 m0 c (c + 1) s.data ∧ Ready3 m0 (c + 1) s.data) st := by
  have hc0 : c < lit% columnCountW := by omega
  have hpb := hF.pr
  have hpn : (pp m0).toNat + lit% placementsBytes ≤ 2 ^ 64 := hpb.2
  have han : (off (pp m0) (24 * c)).toNat = (pp m0).toNat + 24 * c := toNat_off (by omega)
  have hma : NativeRustcVm.Mapped st.data.dmem (off (pp m0) (24 * c)) 24 :=
    Mapped.keeps (mapped_off (N := lit% placementsBytes) hpb.1 (by omega)) hI.b.fr.kept
  have hnw := hF.rod.noWrap .keccakVirtual
  rw [length_virtual] at hnw
  unfold NativeRustcVm.NoWrap at hnw
  have hget := rod_get hF hI.b .keccakVirtual (i := c + 1) (by rw [length_virtual]; exact hc)
  rw [virtual_get hc] at hget
  have hbn : (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1)).toNat =
      (rodataAddr .keccakVirtual).toNat + (c + 1) := toNat_off (b := rodataAddr .keccakVirtual)
    (by omega)
  have hap : NativeRustcVm.Apart (off (pp m0) (24 * c)) 24
      (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1)) 1 := by
    have h := hF.prod .keccakVirtual
    unfold NativeRustcVm.Apart at h ⊢
    rw [length_virtual, show placementsBytes = lit% placementsBytes from rfl] at h
    rw [han, hbn]
    omega
  let env := Env.ofMachine st.data [(off (pp m0) (24 * c), 24),
    (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1), 1)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨hma, by show (off (pp m0) (24 * c)).toNat + 24 ≤ 2 ^ 64; omega⟩, ⟨fun t ht ↦ by
      obtain rfl : t = 0 := by have : t < 1 := ht; omega
      show (st.data.dmem.get? (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1) +
        BitVec.ofNat 64 0)).isSome = true
      rw [NativeRustcVm.addr_add_zero, hget]; rfl, by
      show (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1)).toNat + 1 ≤ 2 ^ 64
      omega⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match env plS0 st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .r15 = off (pp m0) (24 * c) + BitVec.ofInt 64 (40 : Nat)
      rw [hI.r15, BitVec.ofInt_natCast, off_add]
    · show reg st.data .rax + reg st.data .rbp =
        rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1) + BitVec.ofInt 64 (0 : Nat)
      rw [hI.rbp, BitVec.ofInt_natCast, BitVec.add_zero, show reg st.data .rax =
        BitVec.ofNat 64 (c + 1) by rw [← hI.rax, BitVec.ofNat_toNat, BitVec.setWidth_eq],
        BitVec.add_comm]
  have hv : ((Sym.load 1 0 1).eval env).toNat =
      (if virtualF (c + 1) then (1 : UInt8) else 0).toNat :=
    load_byte (by
      show st.data.dmem.get? (rodataAddr .keccakVirtual + BitVec.ofNat 64 (c + 1) +
        BitVec.ofNat 64 0) = _
      rw [NativeRustcVm.addr_add_zero]; exact hget)
  obtain ⟨hok, hw0, hws, hwc, hwd, h15, hK⟩ := ok_b28
  refine stored hF hc0 hI.toKept3 hR (b28_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b28
    (by simp) hpc hwf hm hok hw0 hws hwc hwd fun st1 hm1 hpc1 hb1 hsz hoffs hpl ↦ ?_
  have h15' : reg st1.data .r15 = reg st.data .r15 := by
    show st1.data.regs.get64 .r15 = _
    rw [hm1.regs .r15 _ h15]
    show off (pp m0) (24 * c) + BitVec.ofInt 64 (40 : Nat) = _
    rw [hI.r15, BitVec.ofInt_natCast, off_add]
  have hKc : ∀ r ∈ Reg64.rax :: cs, reg st1.data r = reg st.data r := fun r hr ↦ by
    by_cases h : r = .r15
    · exact h ▸ h15'
    · refine kreg hm1 hK ?_
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with h' | h' | h' | h' | h' | h' | h'
      all_goals first
        | exact absurd h' h
        | simp [h']
  have hI1 : I3 m0 c (c + 1) st1.data :=
    ⟨⟨hb1, (hKc .rbx (by simp [cs])).trans hI.rbx, (hKc .rbp (by simp [cs])).trans hI.rbp,
      (hKc .r12 (by simp [cs])).trans hI.r12, by rw [hKc .r13 (by simp [cs])]; exact hI.r13,
      by rw [hKc .r14 (by simp [cs])]; exact hI.r14, hsz, hoffs, hpl⟩, hI.even,
      by rw [hKc .rax (by simp)]; exact hI.rax, (hKc .r15 (by simp [cs])).trans hI.r15⟩
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := virtualF (c + 1) = false) hpc1 (by
    rw [virt_eq hv]; cases virtualF (c + 1) <;> rfl)
  by_cases ho : virtualF (c + 1) = true
  · obtain ⟨hok, hmem, hsi, -, -, hK⟩ := ok_b29
    refine step0 hF (b29_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b29 nofun
      ((hno (by simp [ho])).trans rfl) hb1 hok hmem fun st2 hm2 hpc2 hb2 hd2 ↦ .done _
        ⟨hpc2.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_17_at),
          hI1.of hb2 hd2 fun r hr ↦ kreg hm2 hK hr, ready_virtual ho (by
            show (st2.data.regs.get64 .rsi).toNat = _
            rw [hm2.regs .rsi _ hsi]; rfl)⟩
  have ho' : virtualF (c + 1) = false := by simpa using ho
  obtain ⟨hok, hmem, hsi, hcx, hdx, hK⟩ := ok_b22
  refine loadPair hF (j := 0) (d := c + 1) (by omega) hc ho' hI1 hI1.rax
    (b22_in_code.trans hp.1 (List.cons_ne_nil _ _)) (o := 0) (o' := -2312) rfl (by rfl) exit_b22 (by simp)
    ((hy ho').trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_16_at))
    hok hmem hsi hcx hdx hK fun st2 env hpc2 hI2 hR ↦ .done _ ⟨hpc2.trans rfl, hI2, hR⟩

/-- **`b23`**: column `c + 1` stored, on to the next pair or out of the loop. -/
theorem next3 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c + 1 < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b23Offset)) (hI : I3 m0 c (c + 1) st.data)
    (hR : Ready3 m0 (c + 1) st.data) :
    Eventually (step1 Host.exe) (fun s ↦ (c + 2 < lit% columnCountW ∧ s.pc =
      Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b24Offset) ∧
      I3 m0 (c + 2) (c + 2) s.data) ∨ (c + 2 = lit% columnCountW ∧ s.pc =
        Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset) ∧
      I3 m0 lit% columnCountW lit% columnCountW s.data)) st := by
  have hpb := hF.pr
  have hpn : (pp m0).toNat + lit% placementsBytes ≤ 2 ^ 64 := hpb.2
  have han : (off (pp m0) (24 * (c + 1))).toNat = (pp m0).toNat + 24 * (c + 1) := toNat_off (by omega)
  have hma : NativeRustcVm.Mapped st.data.dmem (off (pp m0) (24 * (c + 1))) 24 :=
    Mapped.keeps (mapped_off (N := lit% placementsBytes) hpb.1 (by omega)) hI.b.fr.kept
  let env := Env.ofMachine st.data [(off (pp m0) (24 * (c + 1)), 24)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨hma, by show (off (pp m0) (24 * (c + 1))).toNat + 24 ≤ 2 ^ 64; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env plS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .r15 = off (pp m0) (24 * (c + 1)) + BitVec.ofInt 64 (16 : Nat)
      rw [hI.r15, BitVec.ofInt_natCast, off_add, show 24 * c + 40 = 24 * (c + 1) + 16 by omega],
      trivial⟩ trivial trivial trivial
  obtain ⟨hok, hw0, hws, hwc, hwd, hax, h15, hK⟩ := ok_b23
  refine stored hF hc hI.toKept3 hR (b23_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b23
    (by simp) hpc hwf hm hok hw0 hws hwc hwd fun st1 hm1 hpc1 hb1 hsz hoffs hpl ↦ ?_
  have hKc := fun r (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14]) ↦ kreg hm1 hK hr
  have hax1 : ((Sym.bin .add .W64 (.lit 2) (.reg .rax)).eval env).toNat = c + 3 := by
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st.data .rax)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, hI.rax, BitVec.toNat_ofNat]
    omega
  have he := hI.even
  have hI1 : I3 m0 (c + 2) (c + 2) st1.data :=
    ⟨⟨hb1, (hKc .rbx (by simp)).trans hI.rbx, (hKc .rbp (by simp)).trans hI.rbp,
      (hKc .r12 (by simp)).trans hI.r12, by rw [hKc .r13 (by simp)]; exact hI.r13,
      by rw [hKc .r14 (by simp)]; exact hI.r14, hsz, hoffs, hpl⟩, by omega,
      by show (st1.data.regs.get64 .rax).toNat = _; rw [hm1.regs .rax _ hax]; exact hax1,
      by
        show st1.data.regs.get64 .r15 = _
        rw [hm1.regs .r15 _ h15]
        show off (pp m0) (24 * (c + 1)) + BitVec.ofInt 64 (64 : Nat) = _
        rw [BitVec.ofInt_natCast, off_add, show 24 * (c + 1) + 64 = 24 * (c + 2) + 40 by omega]⟩
  simp only [PcOk] at hpc1
  obtain ⟨hy, hno⟩ := pc_of (P := c + 2 = lit% columnCountW) hpc1 (by
    rw [eq_eval, hax1]
    show decide (c + 3 = 259) = _
    exact decide_eq_decide.mpr (by omega))
  by_cases hl : c + 2 = lit% columnCountW
  · refine .done _ (.inr ⟨hl, (hy hl).trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_24_at), ?_⟩)
    rw [← hl]; exact hI1
  · exact .done _ (.inl ⟨by omega, hno hl, hI1⟩)

/-- **The third loop**, from the head at column `c` to `b30` with every placement written. -/
theorem loop3 (hp : Placed code k) (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b24Offset)) (hI : I3 m0 c c st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b30Offset) ∧
      I3 m0 lit% columnCountW lit% columnCountW s.data) st := by
  refine Sym.loop (fun n s ↦ ∃ c, c < lit% columnCountW ∧ lit% columnCountW - c = n ∧ s.pc =
    Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b24Offset) ∧ I3 m0 c c s.data)
    (fun n s ⟨c, hc, hn, hpc, hI⟩ ↦ ?_) ⟨c, hc, rfl, hpc, hI⟩
  have hc1 : c + 1 < lit% columnCountW := by have := hI.even; omega
  refine Eventually.bind (pick0 hp hF hc hpc hI) fun s1 ⟨hpc1, hI1, hR1⟩ ↦ ?_
  refine Eventually.bind (pick1 hp hF hc1 hpc1 hI1 hR1) fun s2 ⟨hpc2, hI2, hR2⟩ ↦ ?_
  refine Eventually.mono (next3 hp hF hc1 hpc2 hI2 hR2) fun s' h ↦ ?_
  rcases h with ⟨hlt, hpc', hI'⟩ | ⟨-, hpc', hI'⟩
  · exact Or.inr ⟨lit% columnCountW - (c + 2), by omega, c + 2, hlt, rfl, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hI'⟩

end

end NativeRustcVmX64.Layout.PlacementsOf
