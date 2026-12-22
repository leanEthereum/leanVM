module

public import NativeRustcX64.SphincsVerify.Fors.TreeWords
public import NativeRustcX64.SphincsVerify.Fors.TreePair

/-!
# A FORS tree's head and leaf (x86-64)

From tree `c`'s head (`AtTree`, `b34`): `b34` spills the opening's address (`144`), the secret's
(`8`), the leaf index (`152`) and the counter (`136`), writes the leaf's address at `768` and zeroes
hasher A (`memset`); `b35 .. b37` absorb `PK.seed`, the address and the secret, `b38` finalizes to
`13688`, `b39` starts the levels at height 0 (`AtNode r c 0` at `b40`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **The callee-saved registers a tree keeps**: R15 `memcpy`, R12 hasher A (`9944`), RBX the value
`vb`, R13 the tree counter `c`, R14 the tree word, RBP `memset`. -/
structure HRx [Labels] (r : Run) (c : Nat) (vb : BitVec 64) (m : MachineData) : Prop where
  r15 : Run.RegIs m .r15 (Labels.label "memcpy").toBitVec
  r12 : Run.RegIs m .r12 (r.off 9944)
  rbx : Run.RegIs m .rbx vb
  r13 : Run.RegIs m .r13 (BitVec.ofNat 64 c)
  r14 : wordBytes (UInt64.ofBitVec (reg m .r14)) = be64 (r.key 0).tree
  rbp : Run.RegIs m .rbp (Labels.label "memset").toBitVec

/-- The registers within a tree's levels: RBX the hasher's buffer (`10144`). -/
abbrev HR [Labels] (r : Run) (c : Nat) (m : MachineData) : Prop := HRx r c (r.off 10144) m

/-- **At a level's head** `b40`: tree `c`, height `z < 10` (R9), the value after `z` steps at
`13688`, the counter at `136`, the registers, the leaf word in R10 (`be32`, then four zero
bytes). -/
structure AtNode [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep0 r c m
  hz : z < 10
  c136 : r.WordAt m 136 c.toUInt64
  regs : HR r c m
  r10 : wordBytes (UInt64.ofBitVec (reg m .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0]
  r9 : Run.RegIs m .r9 (BitVec.ofNat 64 z)
  cur : BytesAt m.dmem (r.off 13688) (forsUpTo r c z)

/-- The callee-saved registers after a block that keeps their values and a call. -/
theorem HRx.of_eq [Labels] {r : Run} {c : Nat} {vb : BitVec 64} {m m₁ : MachineData}
    (h : HRx r c vb m) (e : ∀ y, calleeSaved y = true → reg m₁ y = reg m y) : HRx r c vb m₁ :=
  ⟨(e _ rfl).trans h.r15, (e _ rfl).trans h.r12, (e _ rfl).trans h.rbx, (e _ rfl).trans h.r13,
    by rw [e _ rfl]; exact h.r14, (e _ rfl).trans h.rbp⟩

/-- A statement about the six callee-saved registers. -/
theorem six {P : Reg64 → Prop} (h12 : P .r15) (h13 : P .r12) (h14 : P .rbx) (h15 : P .r13)
    (hbx : P .r14) (hbp : P .rbp) : ∀ y, calleeSaved y = true → P y := by
  intro y hy
  cases y <;> first | exact absurd hy (by native_decide) | assumption

/-- A register a block keeps. -/
theorem regEq [Labels] {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64} (h : S.reg y = some (.reg y)) :
    reg m' y = reg m y :=
  regIs_reg hm h (v := reg m y) rfl

/-- A register a block sets from another register. -/
theorem regIs_via [Labels] {m m' : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine m regions vars ret) S m') {y y' : Reg64}
    (h : S.reg y = some (.reg y')) {v : BitVec 64} (hv : Run.RegIs m y' v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hm.regs y _ h]
  exact hv

/-- The address of tree `c`'s secret computed from `R13`: its opening's address plus `200`. -/
theorem eval_secAddr [Labels] {r : Run} (hpre : r.Pre) {c : Nat} (hc : c < 17) (x : BitVec 64)
    (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 200) (BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 (2188 : Nat))
      (BinOp.apply .mul .W64 x (BitVec.ofNat 64 220))) = r.off (2388 + 220 * c) := by
  rw [eval_openAddr hpre (o := 2188) (by omega) x hx]
  simp only [BinOp.apply, low_W64, ext_W64, Run.off, show 2388 + 220 * c = 200 + (2188 + 220 * c) by omega,
    BitVec.ofNat_add]
  ac_rfl

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem HasherAt.of_kept {m m' : MachineData} {S : SState} (hk : KeptBy r S m m') {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 16936)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m' a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk (by omega) (by rw [hl]; exact hn) hb, hh⟩

omit [Host] in
/-- A callee-saved register a block keeps and a callee keeps. -/
theorem regKeep [Labels] {m m₁ m₂ : MachineData} {regions : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm₁ : Match (Env.ofMachine m regions vars ret) S m₁) (hS : Saved m₁ m₂) {y : Reg64}
    (hy : calleeSaved y = true) (h : S.reg y = some (.reg y)) {v : BitVec 64}
    (hv : Run.RegIs m y v) : Run.RegIs m₂ y v :=
  RegIs.of_saved hS hy (regIs_reg hm₁ h hv)

omit [Host] in
/-- A register's word kept: the property of its value. -/
theorem word_keep [Labels] {m m₂ : MachineData} {y : Reg64} (h : Run.RegIs m₂ y (reg m y))
    {P : BitVec 64 → Prop} (hp : P (reg m y)) : P (reg m₂ y) := by
  unfold Run.RegIs at h
  rw [h]
  exact hp

omit [Host] in
/-- A register's 8 bytes stored. -/
theorem bytesAt_reg8 [Labels] {m m₁ : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m₁) {o : Nat} {y : Reg64} (ho : o + 8 ≤ frameRegion)
    (hw : covers S.mem 0 o 8 (.reg y) = true) :
    BytesAt m₁.dmem (r.off o) (wordBytes (UInt64.ofBitVec (reg m y))) := by
  have := frame_write_val (r := r) hm rfl ho hw
  rwa [show Sym.eval (r.env m vars ret) (.reg y) = reg m y from rfl, bytes_word] at this

omit [Host] in
/-- A register's low 4 bytes stored (`movl`), where the register's word is `k` and four zeros. -/
theorem bytesAt_trunc4 [Labels] {m m₁ : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m₁) {o : Nat} {y : Reg64}
    (ho : o + 4 ≤ frameRegion) (hw : covers S.mem 0 o 4 (.un .trunc .W32 (.reg y)) = true)
    {k : List UInt8} (hy : wordBytes (UInt64.ofBitVec (reg m y)) = k ++ [0, 0, 0, 0])
    (hk : k.length = 4) : BytesAt m₁.dmem (r.off o) k := by
  have := frame_write_val (r := r) hm rfl ho hw
  rw [show Sym.eval (r.env m vars ret) (.un .trunc .W32 (.reg y)) =
    UnOp.apply .trunc .W32 (reg m y) from rfl, bytes4_trunc, bytes_take4, bytes_word, hy,
    List.take_left' hk] at this
  exact this

omit [Host] in
/-- A literal's bytes stored. -/
theorem bytesAt_lit [Labels] {m m₁ : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.env m vars ret) S m₁) {o n v : Nat} (ho : o + n ≤ frameRegion)
    (hw : covers S.mem 0 o n (.lit v) = true) {bs : List UInt8}
    (hb : (List.range n).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := frame_write_val (r := r) hm rfl ho hw
  rwa [show Sym.eval (r.env m vars ret) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

/-- **A tree's head and leaf**: from `AtTree r c` at `b34`, `AtNode r c 0` at `b40`. -/
theorem tree_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c : Nat} {m : MachineData} (h : r.AtTree c m) {R : MachineState → Prop}
    (cont : ∀ m', AtNode r c 0 m' → Eventually (step1 Host.exe) R ⟨m', r.pc b40Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b34Offset⟩ := by
  obtain ⟨hc16, hF, hI, h13, h12, hbx, h15, hbp, h14, h10, h128, h92, hleaves, hSp, hroots⟩ := h
  have hB : Base r c m := ⟨hc16, hI, h128, h92, hleaves, hSp, hroots⟩
  have hHR : HRx r c (r.off 40) m := ⟨h15, h12, hbx, h13, h14, hbp⟩
  have hleaf := leafOf_lt r hc16
  have hlw := NativeRustc.length_wordBytes
  have hseed := length_seed r
  have h13' : m.regs.get64 .r13 = BitVec.ofNat 64 c := h13
  -- b34: the spills, the leaf's address, `memset` of hasher A
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b35Offset).toBitVec
  have hm : Match (r.env m (fun _ ↦ 0) (r.pc b35Offset).toBitVec)
      (frameS [(.rbp, .label "memset")] [(.reg .r13, 17)]) m :=
    match_frameS hpre hF ⟨known_label hbp, trivial⟩
      ⟨by
        show (m.regs.get64 .r13).toNat < 17
        rw [h13', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hc16, trivial⟩
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) run_b34 hwf (fun _ _ ↦ rfl) hm
    fun st₁ hm₁ hpc₁ ↦ ?_
  have hAC : r.AtCall st₁.data := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by native_decide)
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hB₁ : Base r c st₁.data := hB.of_kept hk₁ (by native_decide)
  have hmul : (BinOp.apply .mul .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat = 8 * c := by
    rw [h13']
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hl832 : (Sym.loadx 0 16096 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8).eval
      (r.env m (fun _ ↦ 0) (r.pc b35Offset).toBitVec) = (leafOf r c).toUInt64.toBitVec := by
    show Env.load _ 0 (16096 + (BinOp.apply .mul .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [hmul]
    exact env_load_word rfl (wordAt_leaf hleaves hc16)
  have p8 : r.WordAt st₁.data 8 (addr r (2388 + 220 * c)) :=
    frame_write_word hm₁ rfl (o := 8) (by native_decide)
      (v := .bin .add .W64 (.lit 200) (.bin .add .W64 (.ptr 0 2188) (.bin .mul .W64 (.reg .r13) (.lit 220))))
      (by native_decide) (eval_secAddr hpre hc16 _ h13')
  have p144 : r.WordAt st₁.data 144 (addr r (2188 + 220 * c)) :=
    frame_write_word hm₁ rfl (o := 144) (by native_decide)
      (v := .bin .add .W64 (.ptr 0 2188) (.bin .mul .W64 (.reg .r13) (.lit 220)))
      (by native_decide) (eval_openAddr hpre (o := 2188) (by omega) _ h13')
  have l152 : r.WordAt st₁.data 152 (leafOf r c).toUInt64 :=
    frame_write_word hm₁ rfl (o := 152) (by native_decide)
      (v := .loadx 0 16096 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8) (by native_decide) hl832
  have hK₁ : Keep0 r c st₁.data := ⟨hB₁, p8, p144, l152⟩
  have had : BytesAt st₁.data.dmem (r.off 768) (forsNodeAdrs r.idx c 0 (leafOf r c)) := by
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₁ (o := 768) (n := 1) (v := 0) (by native_decide) (by native_decide) bytes_zero1
    have a1 := bytesAt_reg8 hm₁ (o := 769) (y := .r14) (by native_decide) (by native_decide)
    rw [h14] at a1
    have a2 := bytesAt_lit hm₁ (o := 777) (n := 1) (v := 3) (by native_decide) (by native_decide) bytes_three1
    have a3 := bytesAt_trunc4 hm₁ (o := 778) (y := .r10) (by native_decide) (by native_decide) h10 rfl
    have a4 := bytesAt_lit hm₁ (o := 782) (n := 4) (v := 0) (by native_decide) (by native_decide) bytes_zero4
    have a5 := frame_write_val (r := r) hm₁ rfl (o := 786) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.lit 10)) (.loadx 0 16096 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8))))
      (by native_decide) (by native_decide)
    have hv : Sym.eval (r.env m (fun _ ↦ 0) (r.pc b35Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
          (.lit 10)) (.loadx 0 16096 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8)))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
          (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 10))
          (BitVec.ofNat 64 (leafOf r c)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
        (UnOp.apply .trunc .W32 (m.regs.get64 .r13)) (BitVec.ofNat 64 10))
        ((Sym.loadx 0 16096 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8).eval
          (r.env m (fun _ ↦ 0) (r.pc b35Offset).toBitVec)))) = _
      rw [hl832, h13']
      rfl
    rw [hv, bytes_leafIndex hc16 hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hadl := length_forsNodeAdrs r.idx c 0 (leafOf r c)
  have h0 : Run.RegIs st₁.data .rdi (r.off 9944) := regIs_via hm₁ rfl hHR.r12
  have e₁ : ∀ y, calleeSaved y = true → reg st₁.data y = reg m y :=
    six (P := fun y ↦ reg st₁.data y = reg m y) (regEq hm₁ rfl) (regEq hm₁ rfl)
      (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl) ((regIs_label hm₁ rfl).trans hbp.symm)
  refine memset_then hpre hc (Keep0.callClosed c) hpc₁ hAC hK₁ h0
    (toNat_of_lit hm₁ rfl (by native_decide)) (toNat_of_lit hm₁ rfl (by native_decide)) (by native_decide)
    fun m₂ hF₂ hK₂ hS₂ hkc₂ hz₂ ↦ ?_
  have gR : HRx r c (r.off 40) m₂ := (hHR.of_eq e₁).of_eq fun y hy ↦ hS₂.1 y hy
  have gad := hkc₂ (by rw [hadl]; omega) (by rw [hadl]; omega) had
  have gH : HasherAt r m₂ 9944 [] := ⟨_, hz₂, Keccak.holds_new⟩
  -- b35: `PK.seed`
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) (r.pc b36Offset).toBitVec
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf₂ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₂ (k := [(.rbx, .ptr 0 40)]) ⟨known_ptr gR.rbx, trivial⟩ trivial)
    fun st₃ hm₃ hpc₃ ↦ ?_
  have hAC₃ : r.AtCall st₃.data := Run.AtCall.of_match r hpre hF₂ hm₃ hwf₂ rfl (by native_decide)
  have hk₃ : KeptBy r _ m₂ st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep0 r c st₃.data := hK₂.of_kept hk₃ (by native_decide)
  have e₃ : ∀ y, calleeSaved y = true → reg st₃.data y = reg m₂ y :=
    six (P := fun y ↦ reg st₃.data y = reg m₂ y) (regEq hm₃ rfl) (regEq hm₃ rfl)
      ((regIs_ptr hm₃ (y := .rbx) rfl).trans gR.rbx.symm) (regEq hm₃ rfl) (regEq hm₃ rfl) (regEq hm₃ rfl)
  refine update_then hpre hc (Keep0.callClosed c) hpc₃ hAC₃ hK₃ (a := 9944) (b := 40) (n := 20)
    (regIs_via hm₃ rfl gR.r12) (regIs_ptr hm₃ rfl) (toNat_of_lit hm₃ rfl (by native_decide))
    (by native_decide) (by native_decide) (by native_decide) hseed
    (HasherAt.of_kept hk₃ gH (by native_decide) (by native_decide))
    (take_of_bytesAt hK₃.1.inputs.1 20) fun m₄ hF₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_
  have gR := (gR.of_eq e₃).of_eq fun y hy ↦ hS₄.1 y hy
  have gad := hkc₄ (by rw [hadl]; omega) (by rw [hadl]; omega)
    (hk₃ (by rw [hadl]; omega) (by rw [hadl]; native_decide) gad)
  -- b36: the leaf's address
  have hwf₄ := r.frame_wf hpre hF₄.2.2.2 (fun _ ↦ 0) (r.pc b37Offset).toBitVec
  refine blk r hp b36_in_code (List.cons_ne_nil _ _) run_b36 hwf₄ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₄ (k := []) trivial trivial) fun st₅ hm₅ hpc₅ ↦ ?_
  have hAC₅ : r.AtCall st₅.data := Run.AtCall.of_match r hpre hF₄ hm₅ hwf₄ rfl (by native_decide)
  have hk₅ : KeptBy r _ m₄ st₅.data := keptBy_of_match hpre hm₅ hwf₄
  have hK₅ : Keep0 r c st₅.data := hK₄.of_kept hk₅ (by native_decide)
  have e₅ : ∀ y, calleeSaved y = true → reg st₅.data y = reg m₄ y :=
    six (P := fun y ↦ reg st₅.data y = reg m₄ y) (regEq hm₅ rfl) (regEq hm₅ rfl) (regEq hm₅ rfl)
      (regEq hm₅ rfl) (regEq hm₅ rfl) (regEq hm₅ rfl)
  refine update_then hpre hc (Keep0.callClosed c) hpc₅ hAC₅ hK₅ (a := 9944) (b := 768) (n := 22)
    (regIs_via hm₅ rfl gR.r12) (regIs_ptr hm₅ rfl) (toNat_of_lit hm₅ rfl (by native_decide))
    (by native_decide) (by native_decide) (by native_decide) hadl
    (HasherAt.of_kept hk₅ hH₄ (by native_decide) (by native_decide))
    (hk₅ (by rw [hadl]; omega) (by rw [hadl]; native_decide) gad) fun m₆ hF₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_
  have gR := (gR.of_eq e₅).of_eq fun y hy ↦ hS₆.1 y hy
  -- b37: the secret
  have hwf₆ := r.frame_wf hpre hF₆.2.2.2 (fun _ ↦ 0) (r.pc b38Offset).toBitVec
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) run_b37 hwf₆ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₆ (k := []) trivial trivial) fun st₇ hm₇ hpc₇ ↦ ?_
  have hAC₇ : r.AtCall st₇.data := Run.AtCall.of_match r hpre hF₆ hm₇ hwf₆ rfl (by native_decide)
  have hk₇ : KeptBy r _ m₆ st₇.data := keptBy_of_match hpre hm₇ hwf₆
  have hK₇ : Keep0 r c st₇.data := hK₆.of_kept hk₇ (by native_decide)
  have gR₇ : HR r c st₇.data := ⟨(regEq hm₇ rfl).trans gR.r15, (regEq hm₇ rfl).trans gR.r12,
    regIs_ptr hm₇ rfl, (regEq hm₇ rfl).trans gR.r13, by rw [regEq hm₇ rfl]; exact gR.r14,
    (regEq hm₇ rfl).trans gR.rbp⟩
  have h1 : Run.RegIs st₇.data .rsi (r.off (2388 + 220 * c)) := by
    unfold Run.RegIs reg
    rw [hm₇.regs .rsi _ rfl]
    exact load_word rfl hK₆.2.p8
  have hsecl := length_secret r hc16
  refine update_then hpre hc (Keep0.callClosed c) hpc₇ hAC₇ hK₇ (a := 9944) (b := 2388 + 220 * c) (n := 20)
    (regIs_via hm₇ rfl gR.r12) h1 (toNat_of_lit hm₇ rfl (by native_decide))
    (by native_decide) (by omega) (by omega) hsecl
    (HasherAt.of_kept hk₇ hH₆ (by native_decide) (by native_decide))
    (Inputs.secret hK₇.1.inputs hc16) fun m₈ hF₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_
  have gR := gR₇.of_eq fun y hy ↦ hS₈.1 y hy
  -- b38: `finalize` into `13688`
  have hwf₈ := r.frame_wf hpre hF₈.2.2.2 (fun _ ↦ 0) (r.pc b39Offset).toBitVec
  refine blk r hp b38_in_code (List.cons_ne_nil _ _) run_b38 hwf₈ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₈ (k := []) trivial trivial) fun st₉ hm₉ hpc₉ ↦ ?_
  have hAC₉ : r.AtCall st₉.data := Run.AtCall.of_match r hpre hF₈ hm₉ hwf₈ rfl (by native_decide)
  have hk₉ : KeptBy r _ m₈ st₉.data := keptBy_of_match hpre hm₉ hwf₈
  have hK₉ : Keep0 r c st₉.data := hK₈.of_kept hk₉ (by native_decide)
  have e₉ : ∀ y, calleeSaved y = true → reg st₉.data y = reg m₈ y :=
    six (P := fun y ↦ reg st₉.data y = reg m₈ y) (regEq hm₉ rfl) (regEq hm₉ rfl) (regEq hm₉ rfl)
      (regEq hm₉ rfl) (regEq hm₉ rfl) (regEq hm₉ rfl)
  refine finalize_then hpre hc (Keep0.callClosed c) hpc₉ hAC₉ hK₉ (o := 13688) (a := 9944)
    (regIs_ptr hm₉ rfl) (regIs_via hm₉ rfl gR.r12) (by native_decide) (by native_decide) (by native_decide)
    (HasherAt.of_kept hk₉ hH₈ (by native_decide) (by native_decide)) fun m₁₀ hF₁₀ hK₁₀ hS₁₀ hkc₁₀ hD ↦ ?_
  have gR := (gR.of_eq e₉).of_eq fun y hy ↦ hS₁₀.1 y hy
  have hcur : BytesAt m₁₀.dmem (r.off 13688) (forsUpTo r c 0) := by
    have hD' := take_of_bytesAt hD 20
    have e : forsUpTo r c 0 =
        (Keccak.hashBytes (((([] : List UInt8) ++ r.seed) ++ forsNodeAdrs r.idx c 0 (leafOf r c)) ++
          (openingOf r c).secret)).take 20 := rfl
    rw [e]
    exact hD'
  -- b39: the first level
  have hwf₁₀ := r.frame_wf hpre hF₁₀.2.2.2 (fun _ ↦ 0) (r.pc b40Offset).toBitVec
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) run_b39 hwf₁₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₀ (k := []) trivial trivial) fun st₁₁ hm₁₁ hpc₁₁ ↦ ?_
  have hk₁₁ : KeptBy r _ m₁₀ st₁₁.data := keptBy_of_match hpre hm₁₁ hwf₁₀
  have hK₁₁ : Keep0 r c st₁₁.data := hK₁₀.of_kept hk₁₁ (by native_decide)
  have e₁₁ : ∀ y, calleeSaved y = true → reg st₁₁.data y = reg m₁₀ y :=
    six (P := fun y ↦ reg st₁₁.data y = reg m₁₀ y) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl)
      (regEq hm₁₁ rfl) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl)
  have hl18 := length_forsUpTo r c 0
  have hc136 : r.WordAt st₁₁.data 136 c.toUInt64 := by
    have := bytesAt_reg8 hm₁₁ (o := 136) (y := .r13) (by native_decide) (by native_decide)
    rw [show reg m₁₀ .r13 = BitVec.ofNat 64 c from gR.r13] at this
    exact this
  have hr10 : wordBytes (UInt64.ofBitVec (reg st₁₁.data .r10)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] := by
    unfold reg
    rw [hm₁₁.regs .r10 _ rfl, ← bytes_word]
    exact bytes_load4 (env := r.env m₁₀ (fun _ ↦ 0) (r.pc b40Offset).toBitVec) (k := 0) (o := 92)
      (hK₁₀.1.w92) rfl
  exact pc_at hpc₁₁ (cont _ ⟨Run.Frame.of_match r hpre hF₁₀ hm₁₁ hwf₁₀ rfl
    (frameWrites_of (keepOK0_keepOKB (by native_decide))), hK₁₁, by native_decide, hc136, gR.of_eq e₁₁,
    hr10, regIs_lit hm₁₁ rfl,
    hk₁₁ (by rw [hl18]; omega) (by rw [hl18]; native_decide) hcur⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
