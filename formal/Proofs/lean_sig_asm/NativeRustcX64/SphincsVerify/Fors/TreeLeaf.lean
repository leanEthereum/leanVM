module

public import NativeRustcX64.SphincsVerify.Fors.TreeWords

/-!
# A FORS tree's head and leaf (x86-64)

From tree `c`'s head (`AtTree`, `b32`): `b32` spills the opening's address (`824`), the secret's
(`8`), the leaf index (`832`) and the counter (`784`), writes the leaf's address at `120` and zeroes
hasher A (`memset`); `b33 .. b35` absorb `PK.seed`, the address and the secret, `b36` finalizes to
`5168`, `b37` starts the levels at height 0 (`AtNode r c 0` at `b38`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **The callee-saved registers a tree keeps**: R12 `memcpy`, R13 hasher A (`2000`), R14 `memset`,
R15 its buffer (`2200`), RBX the tree word, RBP the leaf word. -/
structure HR [Labels] (r : Run) (m : MachineData) : Prop where
  r12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec
  r13 : Run.RegIs m .r13 (r.off 2000)
  r14 : Run.RegIs m .r14 (Labels.label "memset").toBitVec
  r15 : Run.RegIs m .r15 (r.off 2200)
  rbx : wordBytes (UInt64.ofBitVec (reg m .rbx)) = be64 (r.key 0).tree
  rbp : wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0]

/-- **At a level's head** `b38`: tree `c`, height `z < 10` (R9), the value after `z` steps at
`5168`, the registers. -/
structure AtNode [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep0 r c m
  hz : z < 10
  regs : HR r m
  r9 : Run.RegIs m .r9 (BitVec.ofNat 64 z)
  cur : BytesAt m.dmem (r.off 5168) (forsUpTo r c z)

/-- The callee-saved registers after a block that keeps their values and a call. -/
theorem HR.of_eq [Labels] {r : Run} {m m₁ : MachineData} (h : HR r m)
    (e : ∀ y, calleeSaved y = true → reg m₁ y = reg m y) : HR r m₁ :=
  ⟨(e _ rfl).trans h.r12, (e _ rfl).trans h.r13, (e _ rfl).trans h.r14, (e _ rfl).trans h.r15,
    by rw [e _ rfl]; exact h.rbx, by rw [e _ rfl]; exact h.rbp⟩

/-- A statement about the six callee-saved registers. -/
theorem six {P : Reg64 → Prop} (h12 : P .r12) (h13 : P .r13) (h14 : P .r14) (h15 : P .r15)
    (hbx : P .rbx) (hbp : P .rbp) : ∀ y, calleeSaved y = true → P y := by
  intro y hy
  cases y <;> first | exact absurd hy (by decide) | assumption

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

/-- The address of tree `c`'s secret computed from `RDI`. -/
theorem eval_secAddr [Labels] {r : Run} (hpre : r.Pre) {c : Nat} {o : Nat}
    (ho : o + 198 * c ≤ 14392) (x : BitVec 64) (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 0)
      (BinOp.apply .mul .W64 x (BitVec.ofNat 64 198))) (BitVec.ofNat 64 o) = r.off (o + 198 * c) := by
  rw [← eval_openAddr hpre ho x hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem HasherAt.of_kept {m m' : MachineData} {S : SState} (hk : KeptBy r S m m') {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 14392)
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

/-- **A tree's head and leaf**: from `AtTree r c` at `b32`, `AtNode r c 0` at `b38`. -/
theorem tree_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c : Nat} {m : MachineData} (h : r.AtTree c m) {R : MachineState → Prop}
    (cont : ∀ m', AtNode r c 0 m' → Eventually (step1 Host.exe) R ⟨m', r.pc b38Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b32Offset⟩ := by
  obtain ⟨hc16, hF, hI, hdi, h13, h15, h14, h12, hbx, hbp, h816, h780, hidx, hleaves, hSp, hroots⟩ := h
  have hB : Base r c m := ⟨hc16, hI, h816, h780, hidx, hleaves, hSp, hroots⟩
  have hHR : HR r m := ⟨h12, h13, h14, h15, hbx, hbp⟩
  have hleaf := leafOf_lt r hc16
  have hlw := NativeRustc.length_wordBytes
  have hseed := length_seed r
  have hdi' : m.regs.get64 .rdi = BitVec.ofNat 64 c := hdi
  -- b32: the spills, the leaf's address, `memset` of hasher A
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b33Offset).toBitVec
  have hm : Match (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec)
      (frameS [(.r14, .label "memset")] [(.reg .rdi, 16)]) m :=
    match_frameS hpre hF ⟨known_label h14, trivial⟩
      ⟨by
        show (m.regs.get64 .rdi).toNat < 16
        rw [hdi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hc16, trivial⟩
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) run_b32 hwf (fun _ _ ↦ rfl) hm
    fun st₁ hm₁ hpc₁ ↦ ?_
  have hAC : r.AtCall st₁.data := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by decide +kernel)
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hB₁ : Base r c st₁.data := hB.of_kept hk₁ (by decide +kernel)
  have hmul : (BinOp.apply .mul .W64 (m.regs.get64 .rdi) (BitVec.ofNat 64 8)).toNat = 8 * c := by
    rw [hdi']
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hl832 : (Sym.loadx 0 8056 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8).eval
      (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec) = (leafOf r c).toUInt64.toBitVec := by
    show Env.load _ 0 (8056 + (BinOp.apply .mul .W64 (m.regs.get64 .rdi) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [hmul]
    exact env_load_word rfl (wordAt_leaf hleaves hc16)
  have p8 : r.WordAt st₁.data 8 (addr r (8876 + 198 * c)) :=
    frame_write_word hm₁ rfl (o := 8) (by decide)
      (v := .bin .add .W64 (.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.reg .rdi) (.lit 198))) (.lit 8876))
      (by decide +kernel) (eval_secAddr hpre (by omega) _ hdi')
  have p824 : r.WordAt st₁.data 824 (addr r (8696 + 198 * c)) :=
    frame_write_word hm₁ rfl (o := 824) (by decide)
      (v := .bin .add .W64 (.lit 8696) (.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.reg .rdi) (.lit 198))))
      (by decide +kernel) (eval_openAddr hpre (by omega) _ hdi')
  have l832 : r.WordAt st₁.data 832 (leafOf r c).toUInt64 :=
    frame_write_word hm₁ rfl (o := 832) (by decide)
      (v := .loadx 0 8056 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8) (by decide +kernel) hl832
  have c784 : r.WordAt st₁.data 784 c.toUInt64 := by
    have := bytesAt_reg8 hm₁ (o := 784) (y := .rdi) (by decide) (by decide +kernel)
    rw [show reg m .rdi = BitVec.ofNat 64 c from hdi] at this
    exact this
  have hK₁ : Keep0 r c st₁.data := ⟨hB₁, p8, p824, l832, c784⟩
  have had : BytesAt st₁.data.dmem (r.off 120) (forsNodeAdrs r.idx c 0 (leafOf r c)) := by
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₁ (o := 120) (n := 1) (v := 0) (by decide) (by decide +kernel) bytes_zero1
    have a1 := bytesAt_reg8 hm₁ (o := 121) (y := .rbx) (by decide) (by decide +kernel)
    rw [hbx] at a1
    have a2 := bytesAt_lit hm₁ (o := 129) (n := 1) (v := 3) (by decide) (by decide +kernel) bytes_three1
    have a3 := bytesAt_trunc4 hm₁ (o := 130) (y := .rbp) (by decide) (by decide +kernel) hbp rfl
    have a4 := bytesAt_lit hm₁ (o := 134) (n := 4) (v := 0) (by decide) (by decide +kernel) bytes_zero4
    have a5 := frame_write_val (r := r) hm₁ rfl (o := 138) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdi))
        (.lit 10)) (.loadx 0 8056 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8))))
      (by decide) (by decide +kernel)
    have hv : Sym.eval (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .rdi))
          (.lit 10)) (.loadx 0 8056 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8)))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
          (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 10))
          (BitVec.ofNat 64 (leafOf r c)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
        (UnOp.apply .trunc .W32 (m.regs.get64 .rdi)) (BitVec.ofNat 64 10))
        ((Sym.loadx 0 8056 (.bin .mul .W64 (.reg .rdi) (.lit 8)) 8).eval
          (r.env m (fun _ ↦ 0) (r.pc b33Offset).toBitVec)))) = _
      rw [hl832, hdi']
      rfl
    rw [hv, bytes_leafIndex hc16 hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hadl := length_forsNodeAdrs r.idx c 0 (leafOf r c)
  have h0 : Run.RegIs st₁.data .rdi (r.off 2000) := regIs_via hm₁ rfl hHR.r13
  have e₁ : ∀ y, calleeSaved y = true → reg st₁.data y = reg m y :=
    six (P := fun y ↦ reg st₁.data y = reg m y) (regEq hm₁ rfl) (regEq hm₁ rfl)
      ((regIs_label hm₁ rfl).trans h14.symm) (regEq hm₁ rfl) (regEq hm₁ rfl) (regEq hm₁ rfl)
  refine memset_then hpre hc (Keep0.callClosed c) hpc₁ hAC hK₁ h0
    (toNat_of_lit hm₁ rfl (by decide)) (toNat_of_lit hm₁ rfl (by decide)) (by decide)
    fun m₂ hF₂ hK₂ hS₂ hkc₂ hz₂ ↦ ?_
  have gR : HR r m₂ := (hHR.of_eq e₁).of_eq fun y hy ↦ hS₂.1 y hy
  have gad := hkc₂ (by rw [hadl]; omega) (by rw [hadl]; omega) had
  have gH : HasherAt r m₂ 2000 [] := ⟨_, hz₂, Keccak.holds_new⟩
  -- b33: `PK.seed`
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) (r.pc b34Offset).toBitVec
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) run_b33 hwf₂ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₂ (k := []) trivial trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  have hAC₃ : r.AtCall st₃.data := Run.AtCall.of_match r hpre hF₂ hm₃ hwf₂ rfl (by decide +kernel)
  have hk₃ : KeptBy r _ m₂ st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep0 r c st₃.data := hK₂.of_kept hk₃ (by decide +kernel)
  have e₃ : ∀ y, calleeSaved y = true → reg st₃.data y = reg m₂ y :=
    six (P := fun y ↦ reg st₃.data y = reg m₂ y) (regEq hm₃ rfl) (regEq hm₃ rfl) (regEq hm₃ rfl)
      (regEq hm₃ rfl) (regEq hm₃ rfl) (regEq hm₃ rfl)
  refine update_then hpre hc (Keep0.callClosed c) hpc₃ hAC₃ hK₃ (a := 2000) (b := 40) (n := 18)
    (regIs_via hm₃ rfl gR.r13) (regIs_ptr hm₃ rfl) (toNat_of_lit hm₃ rfl (by decide))
    (by decide) (by decide) (by decide) hseed
    (HasherAt.of_kept hk₃ gH (by decide) (by decide +kernel))
    (take_of_bytesAt hK₃.1.inputs.1 18) fun m₄ hF₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_
  have gR := (gR.of_eq e₃).of_eq fun y hy ↦ hS₄.1 y hy
  have gad := hkc₄ (by rw [hadl]; omega) (by rw [hadl]; omega)
    (hk₃ (by rw [hadl]; omega) (by rw [hadl]; decide +kernel) gad)
  -- b34: the leaf's address
  have hwf₄ := r.frame_wf hpre hF₄.2.2.2 (fun _ ↦ 0) (r.pc b35Offset).toBitVec
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) run_b34 hwf₄ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₄ (k := []) trivial trivial) fun st₅ hm₅ hpc₅ ↦ ?_
  have hAC₅ : r.AtCall st₅.data := Run.AtCall.of_match r hpre hF₄ hm₅ hwf₄ rfl (by decide +kernel)
  have hk₅ : KeptBy r _ m₄ st₅.data := keptBy_of_match hpre hm₅ hwf₄
  have hK₅ : Keep0 r c st₅.data := hK₄.of_kept hk₅ (by decide +kernel)
  have e₅ : ∀ y, calleeSaved y = true → reg st₅.data y = reg m₄ y :=
    six (P := fun y ↦ reg st₅.data y = reg m₄ y) (regEq hm₅ rfl) (regEq hm₅ rfl) (regEq hm₅ rfl)
      (regEq hm₅ rfl) (regEq hm₅ rfl) (regEq hm₅ rfl)
  refine update_then hpre hc (Keep0.callClosed c) hpc₅ hAC₅ hK₅ (a := 2000) (b := 120) (n := 22)
    (regIs_via hm₅ rfl gR.r13) (regIs_ptr hm₅ rfl) (toNat_of_lit hm₅ rfl (by decide))
    (by decide) (by decide) (by decide) hadl
    (HasherAt.of_kept hk₅ hH₄ (by decide) (by decide +kernel))
    (hk₅ (by rw [hadl]; omega) (by rw [hadl]; decide +kernel) gad) fun m₆ hF₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_
  have gR := (gR.of_eq e₅).of_eq fun y hy ↦ hS₆.1 y hy
  -- b35: the secret
  have hwf₆ := r.frame_wf hpre hF₆.2.2.2 (fun _ ↦ 0) (r.pc b36Offset).toBitVec
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf₆ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₆ (k := []) trivial trivial) fun st₇ hm₇ hpc₇ ↦ ?_
  have hAC₇ : r.AtCall st₇.data := Run.AtCall.of_match r hpre hF₆ hm₇ hwf₆ rfl (by decide +kernel)
  have hk₇ : KeptBy r _ m₆ st₇.data := keptBy_of_match hpre hm₇ hwf₆
  have hK₇ : Keep0 r c st₇.data := hK₆.of_kept hk₇ (by decide +kernel)
  have e₇ : ∀ y, calleeSaved y = true → reg st₇.data y = reg m₆ y :=
    six (P := fun y ↦ reg st₇.data y = reg m₆ y) (regEq hm₇ rfl) (regEq hm₇ rfl) (regEq hm₇ rfl)
      (regEq hm₇ rfl) (regEq hm₇ rfl) (regEq hm₇ rfl)
  have h1 : Run.RegIs st₇.data .rsi (r.off (8876 + 198 * c)) := by
    unfold Run.RegIs reg
    rw [hm₇.regs .rsi _ rfl]
    exact load_word rfl hK₆.2.p8
  have hsecl := length_secret r hc16
  refine update_then hpre hc (Keep0.callClosed c) hpc₇ hAC₇ hK₇ (a := 2000) (b := 8876 + 198 * c) (n := 18)
    (regIs_via hm₇ rfl gR.r13) h1 (toNat_of_lit hm₇ rfl (by decide))
    (by decide) (by omega) (by omega) hsecl
    (HasherAt.of_kept hk₇ hH₆ (by decide) (by decide +kernel))
    (Inputs.secret hK₇.1.inputs hc16) fun m₈ hF₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_
  have gR := (gR.of_eq e₇).of_eq fun y hy ↦ hS₈.1 y hy
  -- b36: `finalize` into `5168`
  have hwf₈ := r.frame_wf hpre hF₈.2.2.2 (fun _ ↦ 0) (r.pc b37Offset).toBitVec
  refine blk r hp b36_in_code (List.cons_ne_nil _ _) run_b36 hwf₈ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₈ (k := []) trivial trivial) fun st₉ hm₉ hpc₉ ↦ ?_
  have hAC₉ : r.AtCall st₉.data := Run.AtCall.of_match r hpre hF₈ hm₉ hwf₈ rfl (by decide +kernel)
  have hk₉ : KeptBy r _ m₈ st₉.data := keptBy_of_match hpre hm₉ hwf₈
  have hK₉ : Keep0 r c st₉.data := hK₈.of_kept hk₉ (by decide +kernel)
  have e₉ : ∀ y, calleeSaved y = true → reg st₉.data y = reg m₈ y :=
    six (P := fun y ↦ reg st₉.data y = reg m₈ y) (regEq hm₉ rfl) (regEq hm₉ rfl) (regEq hm₉ rfl)
      (regEq hm₉ rfl) (regEq hm₉ rfl) (regEq hm₉ rfl)
  refine finalize_then hpre hc (Keep0.callClosed c) hpc₉ hAC₉ hK₉ (o := 5168) (a := 2000)
    (regIs_ptr hm₉ rfl) (regIs_via hm₉ rfl gR.r13) (by decide) (by decide) (by decide)
    (HasherAt.of_kept hk₉ hH₈ (by decide) (by decide +kernel)) fun m₁₀ hF₁₀ hK₁₀ hS₁₀ hkc₁₀ hD ↦ ?_
  have gR := (gR.of_eq e₉).of_eq fun y hy ↦ hS₁₀.1 y hy
  have hcur : BytesAt m₁₀.dmem (r.off 5168) (forsUpTo r c 0) := by
    have hD' := take_of_bytesAt hD 18
    have e : forsUpTo r c 0 =
        (Keccak.hashBytes (((([] : List UInt8) ++ r.seed) ++ forsNodeAdrs r.idx c 0 (leafOf r c)) ++
          (openingOf r c).secret)).take 18 := rfl
    rw [e]
    exact hD'
  -- b37: the first level
  have hwf₁₀ := r.frame_wf hpre hF₁₀.2.2.2 (fun _ ↦ 0) (r.pc b38Offset).toBitVec
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) run_b37 hwf₁₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₀ (k := []) trivial trivial) fun st₁₁ hm₁₁ hpc₁₁ ↦ ?_
  have hk₁₁ : KeptBy r _ m₁₀ st₁₁.data := keptBy_of_match hpre hm₁₁ hwf₁₀
  have hK₁₁ : Keep0 r c st₁₁.data := hK₁₀.of_kept hk₁₁ (by decide +kernel)
  have e₁₁ : ∀ y, calleeSaved y = true → reg st₁₁.data y = reg m₁₀ y :=
    six (P := fun y ↦ reg st₁₁.data y = reg m₁₀ y) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl)
      (regEq hm₁₁ rfl) (regEq hm₁₁ rfl) (regEq hm₁₁ rfl)
  have hl18 := length_forsUpTo r c 0
  exact pc_at hpc₁₁ (cont _ ⟨Run.Frame.of_match r hpre hF₁₀ hm₁₁ hwf₁₀ rfl
    (frameWrites_of (keepOK0_keepOKB (by decide +kernel))), hK₁₁, by decide, gR.of_eq e₁₁,
    regIs_lit hm₁₁ rfl,
    hk₁₁ (by rw [hl18]; omega) (by rw [hl18]; decide +kernel) hcur⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
