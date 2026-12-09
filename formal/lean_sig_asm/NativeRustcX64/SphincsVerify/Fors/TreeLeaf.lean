module

public import NativeRustcX64.SphincsVerify.Fors.TreeWords

/-!
# A FORS tree's head and leaf (x86-64)

From tree `c`'s head (`AtTree`, `b44`): `b44` spills the opening's address (`184`), the secret's
(`8`) and the leaf index (`192`), writes the leaf's address at `680` and zeroes hasher A
(`memset`); `b45 .. b47` absorb `PK.seed`, the address and the secret, `b48` finalizes to `8816`,
`b49` spills `c` (`176`) and starts the levels at height 0 (`AtNode r c 0` at `b50`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At a level's head** `b50`: tree `c`, height `z < 10` (R9), the value after `z` steps at
`8816`, the counter at `176`, R13 the tree counter, R12 the tree word, RBP the key pair word, R15
hasher A, RBX the hasher's buffer, R14 `memcpy`. -/
structure AtNode [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep1 r c m
  hz : z < 10
  r9 : Run.RegIs m .r9 (BitVec.ofNat 64 z)
  r13 : Run.RegIs m .r13 (BitVec.ofNat 64 c)
  r12 : wordBytes (UInt64.ofBitVec (reg m .r12)) = be64 (r.key 0).tree
  rbp : wordBytes (UInt64.ofBitVec (reg m .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0]
  r15 : Run.RegIs m .r15 (r.off 3272)
  rbx : Run.RegIs m .rbx (r.off 3472)
  r14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec
  cur : BytesAt m.dmem (r.off 8816) (forsUpTo r c z)

end

public section

variable [Host] {r : Run}

omit [Host] in
theorem HasherAt.of_kept {m m' : MachineData} {S : SState} (hk : KeptBy r S m m') {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 25784)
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

/-- **A tree's head and leaf**: from `AtTree r c` at `b44`, `AtNode r c 0` at `b50`. -/
theorem tree_head (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c : Nat} {m : MachineData} (h : r.AtTree c m) {R : MachineState → Prop}
    (cont : ∀ m', AtNode r c 0 m' → Eventually (step1 Host.exe) R ⟨m', r.pc b50Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b44Offset⟩ := by
  obtain ⟨hc28, hF, hI, h13, hbx, hcx, h14, h15, h12, hbp, h168, h132, hidx, hleaves, hSp, hroots⟩ := h
  have hB : Base r c m := ⟨hc28, hI, h168, h132, hidx, hleaves, hSp, hroots⟩
  have hleaf := leafOf_lt r hc28
  have hlw := NativeRustc.length_wordBytes
  have hseed := length_seed r
  -- b44: the spills, the leaf's address, `memset` of hasher A
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b45Offset).toBitVec
  have hm : Match (r.env m (fun _ ↦ 0) (r.pc b45Offset).toBitVec)
      (frameS [(.rcx, .label "memset"), (.r15, .ptr 0 3272)] [(.reg .r13, 28)]) m :=
    match_frameS hpre hF ⟨known_label hcx, known_ptr h15, trivial⟩
      ⟨by
        show (m.regs.get64 .r13).toNat < 28
        rw [show m.regs.get64 .r13 = BitVec.ofNat 64 c from h13, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by simp [Width.bits]; omega)]
        exact hc28, trivial⟩
  refine blk r hp b44_in_code (List.cons_ne_nil _ _) run_b44 hwf (fun _ _ ↦ rfl) hm
    fun st₁ hm₁ hpc₁ ↦ ?_
  have hAC : r.AtCall st₁.data := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by decide +kernel)
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hB₁ : Base r c st₁.data := hB.of_kept hk₁ (by decide +kernel)
  have h13' : m.regs.get64 .r13 = BitVec.ofNat 64 c := h13
  have hmul : (BinOp.apply .mul .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat = 8 * c := by
    rw [h13']
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hl192 : (Sym.loadx 0 10120 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8).eval
      (r.env m (fun _ ↦ 0) (r.pc b45Offset).toBitVec) = (leafOf r c).toUInt64.toBitVec := by
    show Env.load _ 0 (10120 + (BinOp.apply .mul .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [hmul]
    exact env_load_word rfl (wordAt_leaf hleaves hc28)
  have p8 : r.WordAt st₁.data 8 (addr r (14688 + 198 * c)) :=
    frame_write_word hm₁ rfl (o := 8) (by decide)
      (v := .bin .add .W64 (.lit 14688) (.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.reg .r13) (.lit 198))))
      (by decide +kernel) (eval_openAddr hpre (by omega) _ h13')
  have p184 : r.WordAt st₁.data 184 (addr r (14508 + 198 * c)) :=
    frame_write_word hm₁ rfl (o := 184) (by decide)
      (v := .bin .add .W64 (.lit 14508) (.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.reg .r13) (.lit 198))))
      (by decide +kernel) (eval_openAddr hpre (by omega) _ h13')
  have l192 : r.WordAt st₁.data 192 (leafOf r c).toUInt64 :=
    frame_write_word hm₁ rfl (o := 192) (by decide)
      (v := .loadx 0 10120 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8) (by decide +kernel) hl192
  have hK₁ : Keep0 r c st₁.data := ⟨hB₁, p8, p184, l192⟩
  have had : BytesAt st₁.data.dmem (r.off 680) (forsNodeAdrs r.idx c 0 (leafOf r c)) := by
    rw [nodeAdrs_eq']
    have a0 := bytesAt_lit hm₁ (o := 680) (n := 1) (v := 0) (by decide) (by decide +kernel) bytes_zero1
    have a1 := bytesAt_reg8 hm₁ (o := 681) (y := .r12) (by decide) (by decide +kernel)
    rw [h12] at a1
    have a2 := bytesAt_lit hm₁ (o := 689) (n := 1) (v := 3) (by decide) (by decide +kernel) bytes_three1
    have a3 := bytesAt_trunc4 hm₁ (o := 690) (y := .rbp) (by decide) (by decide +kernel) hbp rfl
    have a4 := bytesAt_lit hm₁ (o := 694) (n := 4) (v := 0) (by decide) (by decide +kernel) bytes_zero4
    have a5 := frame_write_val (r := r) hm₁ rfl (o := 698) (n := 4)
      (v := .un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
        (.lit 10)) (.loadx 0 10120 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8))))
      (by decide) (by decide +kernel)
    have hv : Sym.eval (r.env m (fun _ ↦ 0) (r.pc b45Offset).toBitVec)
        (.un .trunc .W32 (.un .bswap .W32 (.bin .or .W32 (.bin .shl .W32 (.un .trunc .W32 (.reg .r13))
          (.lit 10)) (.loadx 0 10120 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8)))) =
        UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
          (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 10))
          (BitVec.ofNat 64 (leafOf r c)))) := by
      show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (BinOp.apply .or .W32 (BinOp.apply .shl .W32
        (UnOp.apply .trunc .W32 (m.regs.get64 .r13)) (BitVec.ofNat 64 10))
        ((Sym.loadx 0 10120 (.bin .mul .W64 (.reg .r13) (.lit 8)) 8).eval
          (r.env m (fun _ ↦ 0) (r.pc b45Offset).toBitVec)))) = _
      rw [hl192, h13']
      rfl
    rw [hv, bytes_leafIndex hc28 hleaf] at a5
    exact BytesAt.adrs a0 a1 a2 a3 a4 a5
  have hadl := length_forsNodeAdrs r.idx c 0 (leafOf r c)
  have h0 : Run.RegIs st₁.data .rdi (r.off 3272) := regIs_ptr hm₁ rfl
  refine memset_then hpre hc (Keep0.callClosed c) hpc₁ hAC hK₁ h0
    (toNat_of_lit hm₁ rfl (by decide)) (toNat_of_lit hm₁ rfl (by decide)) (by decide)
    fun m₂ hF₂ hK₂ hS₂ hkc₂ hz₂ ↦ ?_
  have g12 : wordBytes (UInt64.ofBitVec (reg m₂ .r12)) = be64 (r.key 0).tree :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
      (regKeep hm₁ hS₂ rfl rfl (v := reg m .r12) rfl) h12
  have gbp : wordBytes (UInt64.ofBitVec (reg m₂ .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] :=
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regKeep hm₁ hS₂ rfl rfl (v := reg m .rbp) rfl) hbp
  have g13 : Run.RegIs m₂ .r13 (BitVec.ofNat 64 c) := regKeep hm₁ hS₂ rfl rfl h13
  have gbx : Run.RegIs m₂ .rbx (r.off 16) := regKeep hm₁ hS₂ rfl rfl hbx
  have g14 : Run.RegIs m₂ .r14 (Labels.label "memcpy").toBitVec := regKeep hm₁ hS₂ rfl rfl h14
  have g15 : Run.RegIs m₂ .r15 (r.off 3272) := RegIs.of_saved hS₂ rfl (regIs_ptr hm₁ rfl)
  have gad := hkc₂ (by rw [hadl]; omega) (by rw [hadl]; omega) had
  have gH : HasherAt r m₂ 3272 [] := ⟨_, hz₂, Keccak.holds_new⟩
  -- b45: `PK.seed`
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) (r.pc b46Offset).toBitVec
  refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf₂ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₂ ⟨known_ptr gbx, known_ptr g15, trivial⟩ trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  have hAC₃ : r.AtCall st₃.data := Run.AtCall.of_match r hpre hF₂ hm₃ hwf₂ rfl (by decide +kernel)
  have hk₃ : KeptBy r _ m₂ st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep0 r c st₃.data := hK₂.of_kept hk₃ (by decide +kernel)
  refine update_then hpre hc (Keep0.callClosed c) hpc₃ hAC₃ hK₃ (a := 3272) (b := 16) (n := 18)
    (regIs_ptr hm₃ rfl) (regIs_ptr hm₃ rfl) (toNat_of_lit hm₃ rfl (by decide))
    (by decide) (by decide) (by decide) hseed
    (HasherAt.of_kept hk₃ gH (by decide) (by decide +kernel))
    (take_of_bytesAt hK₃.1.inputs.1 18) fun m₄ hF₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_
  have g12 := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
    (regKeep hm₃ hS₄ rfl rfl (v := reg m₂ .r12) rfl) g12
  have gbp := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
    (regKeep hm₃ hS₄ rfl rfl (v := reg m₂ .rbp) rfl) gbp
  have g13 : Run.RegIs m₄ .r13 (BitVec.ofNat 64 c) := regKeep hm₃ hS₄ rfl rfl g13
  have g14 : Run.RegIs m₄ .r14 (Labels.label "memcpy").toBitVec := regKeep hm₃ hS₄ rfl rfl g14
  have g15 : Run.RegIs m₄ .r15 (r.off 3272) := RegIs.of_saved hS₄ rfl (regIs_ptr hm₃ rfl)
  have gad := hkc₄ (by rw [hadl]; omega) (by rw [hadl]; omega)
    (hk₃ (by rw [hadl]; omega) (by rw [hadl]; decide +kernel) gad)
  -- b46: the leaf's address
  have hwf₄ := r.frame_wf hpre hF₄.2.2.2 (fun _ ↦ 0) (r.pc b47Offset).toBitVec
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) run_b46 hwf₄ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₄ ⟨known_ptr g15, trivial⟩ trivial) fun st₅ hm₅ hpc₅ ↦ ?_
  have hAC₅ : r.AtCall st₅.data := Run.AtCall.of_match r hpre hF₄ hm₅ hwf₄ rfl (by decide +kernel)
  have hk₅ : KeptBy r _ m₄ st₅.data := keptBy_of_match hpre hm₅ hwf₄
  have hK₅ : Keep0 r c st₅.data := hK₄.of_kept hk₅ (by decide +kernel)
  refine update_then hpre hc (Keep0.callClosed c) hpc₅ hAC₅ hK₅ (a := 3272) (b := 680) (n := 22)
    (regIs_ptr hm₅ rfl) (regIs_ptr hm₅ rfl) (toNat_of_lit hm₅ rfl (by decide))
    (by decide) (by decide) (by decide) hadl
    (HasherAt.of_kept hk₅ hH₄ (by decide) (by decide +kernel))
    (hk₅ (by rw [hadl]; omega) (by rw [hadl]; decide +kernel) gad) fun m₆ hF₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_
  have g12 := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
    (regKeep hm₅ hS₆ rfl rfl (v := reg m₄ .r12) rfl) g12
  have gbp := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
    (regKeep hm₅ hS₆ rfl rfl (v := reg m₄ .rbp) rfl) gbp
  have g13 : Run.RegIs m₆ .r13 (BitVec.ofNat 64 c) := regKeep hm₅ hS₆ rfl rfl g13
  have g14 : Run.RegIs m₆ .r14 (Labels.label "memcpy").toBitVec := regKeep hm₅ hS₆ rfl rfl g14
  have g15 : Run.RegIs m₆ .r15 (r.off 3272) := RegIs.of_saved hS₆ rfl (regIs_ptr hm₅ rfl)
  -- b47: the secret
  have hwf₆ := r.frame_wf hpre hF₆.2.2.2 (fun _ ↦ 0) (r.pc b48Offset).toBitVec
  refine blk r hp b47_in_code (List.cons_ne_nil _ _) run_b47 hwf₆ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₆ ⟨known_ptr g15, trivial⟩ trivial) fun st₇ hm₇ hpc₇ ↦ ?_
  have hAC₇ : r.AtCall st₇.data := Run.AtCall.of_match r hpre hF₆ hm₇ hwf₆ rfl (by decide +kernel)
  have hk₇ : KeptBy r _ m₆ st₇.data := keptBy_of_match hpre hm₇ hwf₆
  have hK₇ : Keep0 r c st₇.data := hK₆.of_kept hk₇ (by decide +kernel)
  have h1 : Run.RegIs st₇.data .rsi (r.off (14688 + 198 * c)) := by
    unfold Run.RegIs reg
    rw [hm₇.regs .rsi _ rfl]
    exact load_word rfl hK₆.2.p8
  have hsecl := length_secret r hc28
  refine update_then hpre hc (Keep0.callClosed c) hpc₇ hAC₇ hK₇ (a := 3272) (b := 14688 + 198 * c) (n := 18)
    (regIs_ptr hm₇ rfl) h1 (toNat_of_lit hm₇ rfl (by decide))
    (by decide) (by omega) (by omega) hsecl
    (HasherAt.of_kept hk₇ hH₆ (by decide) (by decide +kernel))
    (Inputs.secret hK₇.1.inputs hc28) fun m₈ hF₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_
  have g12 := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
    (regKeep hm₇ hS₈ rfl rfl (v := reg m₆ .r12) rfl) g12
  have gbp := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
    (regKeep hm₇ hS₈ rfl rfl (v := reg m₆ .rbp) rfl) gbp
  have g13 : Run.RegIs m₈ .r13 (BitVec.ofNat 64 c) := regKeep hm₇ hS₈ rfl rfl g13
  have g14 : Run.RegIs m₈ .r14 (Labels.label "memcpy").toBitVec := regKeep hm₇ hS₈ rfl rfl g14
  have g15 : Run.RegIs m₈ .r15 (r.off 3272) := RegIs.of_saved hS₈ rfl (regIs_ptr hm₇ rfl)
  have gbx : Run.RegIs m₈ .rbx (r.off 3472) := RegIs.of_saved hS₈ rfl (regIs_ptr hm₇ rfl)
  -- b48: `finalize` into `8816`
  have hwf₈ := r.frame_wf hpre hF₈.2.2.2 (fun _ ↦ 0) (r.pc b49Offset).toBitVec
  refine blk r hp b48_in_code (List.cons_ne_nil _ _) run_b48 hwf₈ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₈ ⟨known_ptr g15, trivial⟩ trivial) fun st₉ hm₉ hpc₉ ↦ ?_
  have hAC₉ : r.AtCall st₉.data := Run.AtCall.of_match r hpre hF₈ hm₉ hwf₈ rfl (by decide +kernel)
  have hk₉ : KeptBy r _ m₈ st₉.data := keptBy_of_match hpre hm₉ hwf₈
  have hK₉ : Keep0 r c st₉.data := hK₈.of_kept hk₉ (by decide +kernel)
  refine finalize_then hpre hc (Keep0.callClosed c) hpc₉ hAC₉ hK₉ (o := 8816) (a := 3272)
    (regIs_ptr hm₉ rfl) (regIs_ptr hm₉ rfl) (by decide) (by decide) (by decide)
    (HasherAt.of_kept hk₉ hH₈ (by decide) (by decide +kernel)) fun m₁₀ hF₁₀ hK₁₀ hS₁₀ hkc₁₀ hD ↦ ?_
  have g12 := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
    (regKeep hm₉ hS₁₀ rfl rfl (v := reg m₈ .r12) rfl) g12
  have gbp := word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
    (regKeep hm₉ hS₁₀ rfl rfl (v := reg m₈ .rbp) rfl) gbp
  have g13 : Run.RegIs m₁₀ .r13 (BitVec.ofNat 64 c) := regKeep hm₉ hS₁₀ rfl rfl g13
  have g14 : Run.RegIs m₁₀ .r14 (Labels.label "memcpy").toBitVec := regKeep hm₉ hS₁₀ rfl rfl g14
  have g15 : Run.RegIs m₁₀ .r15 (r.off 3272) := RegIs.of_saved hS₁₀ rfl (regIs_ptr hm₉ rfl)
  have gbx : Run.RegIs m₁₀ .rbx (r.off 3472) := regKeep hm₉ hS₁₀ rfl rfl gbx
  have hcur : BytesAt m₁₀.dmem (r.off 8816) (forsUpTo r c 0) := by
    have hD' := take_of_bytesAt hD 18
    have e : forsUpTo r c 0 =
        (Keccak.hashBytes (((([] : List UInt8) ++ r.seed) ++ forsNodeAdrs r.idx c 0 (leafOf r c)) ++
          (openingOf r c).secret)).take 18 := rfl
    rw [e]
    exact hD'
  -- b49: the counter, the first level
  have hwf₁₀ := r.frame_wf hpre hF₁₀.2.2.2 (fun _ ↦ 0) (r.pc b50Offset).toBitVec
  refine blk r hp b49_in_code (List.cons_ne_nil _ _) run_b49 hwf₁₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₀ (k := []) trivial trivial) fun st₁₁ hm₁₁ hpc₁₁ ↦ ?_
  have hk₁₁ : KeptBy r _ m₁₀ st₁₁.data := keptBy_of_match hpre hm₁₁ hwf₁₀
  have hK₁₁ : Keep0 r c st₁₁.data := hK₁₀.of_kept hk₁₁ (by decide +kernel)
  have c176 : C176 r c st₁₁.data := by
    have := bytesAt_reg8 hm₁₁ (o := 176) (y := .r13) (by decide) (by decide +kernel)
    rw [show reg m₁₀ .r13 = BitVec.ofNat 64 c from g13] at this
    exact this
  have hl18 := length_forsUpTo r c 0
  exact pc_at hpc₁₁ (cont _ ⟨Run.Frame.of_match r hpre hF₁₀ hm₁₁ hwf₁₀ rfl
    (frameWrites_of (keepOK0_keepOKB (by decide +kernel))), ⟨hK₁₁, c176⟩, by decide,
    regIs_lit hm₁₁ rfl, regIs_reg hm₁₁ rfl g13,
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be64 (r.key 0).tree)
      (regIs_reg hm₁₁ rfl (v := reg m₁₀ .r12) rfl) g12,
    word_keep (P := fun v ↦ wordBytes (UInt64.ofBitVec v) = be32 (r.key 0).leaf ++ [0, 0, 0, 0])
      (regIs_reg hm₁₁ rfl (v := reg m₁₀ .rbp) rfl) gbp,
    regIs_reg hm₁₁ rfl g15, regIs_reg hm₁₁ rfl gbx, regIs_reg hm₁₁ rfl g14,
    hk₁₁ (by rw [hl18]; omega) (by rw [hl18]; decide +kernel) hcur⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
