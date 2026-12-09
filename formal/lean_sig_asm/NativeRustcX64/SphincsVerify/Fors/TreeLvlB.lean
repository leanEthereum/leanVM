module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlA

/-!
# A level's hasher (x86-64)

From `N1` at `b51` (hasher A zero): the seed copied into the buffer (`b51`), the address (`b59`,
`memcpy` of 22 bytes) and the children (`b69`, `memcpy` of 36 bytes) appended, the counts through
`b60` and `b70`, the dead `keccak_f` paths skipped (the buffer's length is 18, 40, 76: never
136): `N2` at `b74` with the buffer `seed | address | children` (**`node_fill`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b74`**: the hasher's state zero, its buffer the 76 bytes `seed | address | children`. -/
structure N2 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep2 r c z m
  hz : z < 10
  r15 : Run.RegIs m .r15 (r.off 3272)
  r14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec
  r13 : Run.RegIs m .r13 (BitVec.ofNat 64 76)
  st : BytesAt m.dmem (r.off 3272) (List.replicate 200 0)
  buf : BytesAt m.dmem (r.off 3472) (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)

end

public section

variable [Host] {r : Run}

/-- **The hasher's fill**: from `N1 r c z` at `b51`, `N2 r c z` at `b74`. -/
theorem node_fill (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : N1 r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N2 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b74Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b51Offset⟩ := by
  obtain ⟨hF, hK, hz, h15, hbx, h14, hz344⟩ := h
  have hc28 := hK.1.1.1.hc
  have hseed := length_seed r
  have hadl := length_forsNodeAdrs r.idx c (z + 1) (leafOf r c >>> (z + 1))
  have hchl := length_childrenOf r hc28 hz
  have hadn : (nodeAdrsOf r c z).length = 22 := hadl
  have hlw := NativeRustc.length_wordBytes
  -- b51: `PK.seed` into the buffer, the count 18
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have h3608 : BytesAt m.dmem (r.off 3608) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    have e : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 := by decide
    rw [e]
    have := zeros_at hz344 336 8 (by omega)
    rwa [Run.off_add] at this
  refine blk r hp b51_in_code (by decide) run_b51 hwf (fun _ h ↦ nomatch h)
    (match_litS hpre hF (k := hk) ⟨known_ptr h15, known_ptr hbx, known_label h14, trivial⟩ h3608)
    fun st₁ hm₁ hpc₁ ↦ ?_
  refine pc_at ((pc_true hpc₁).trans (labelAt r hp b54_in_code rfl)) ?_
  have hF₁ : r.Frame st₁.data :=
    Run.Frame.of_match r hpre hF hm₁ hwf rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hK₁ : Keep2 r c z st₁.data := hK.of_kept hk₁ (by decide +kernel) hz
  have hseedB : BytesAt st₁.data.dmem (r.off 3472) r.seed := by
    have hs : BytesAt m.dmem (r.off 16) r.seed := take_of_bytesAt hK.1.1.1.inputs.1 18
    refine copy18 hm₁ (b := r.base) (sz := 25792) (o := 3472) rfl (by decide) (v1 := .load 0 16 8)
      (v2 := .load 0 24 8) (u3 := .load 0 32 2) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hseed ?_ ?_ ?_
    · exact bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 16) hs (d := 0) (n := 8) (by omega) (by omega)
    · exact bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 16) hs (d := 8) (n := 8) (by omega) (by omega)
    · have := bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 16) hs (d := 16) (n := 2) (by omega) (by omega)
      rwa [List.take_of_length_le (by simp [hseed])] at this
  have hcnt : r.WordAt st₁.data 3608 (18 : UInt64) := by
    have := bytesAt_lit hm₁ (o := 3608) (n := 8) (v := 18) (by decide) (by decide +kernel)
      (bs := wordBytes (18 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have hst : BytesAt st₁.data.dmem (r.off 3272) (List.replicate 200 0) :=
    hk₁ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel)
      (by have := take_of_bytesAt hz344 200
          rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this)
  have g13 : Run.RegIs st₁.data .r13 (BitVec.ofNat 64 18) := regIs_lit hm₁ rfl
  have g14 : Run.RegIs st₁.data .r14 (Labels.label "memcpy").toBitVec := regIs_label hm₁ rfl
  have g15 : Run.RegIs st₁.data .r15 (r.off 3272) := regIs_ptr hm₁ rfl
  -- b54
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b54_in_code (by decide) run_b54 hwf₁ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁ (k := []) trivial trivial) fun st₂ hm₂ hpc₂ ↦ ?_
  refine pc_at (hpc₂.trans (labelAt r hp b57_in_code rfl)) ?_
  have hF₂ : r.Frame st₂.data :=
    Run.Frame.of_match r hpre hF₁ hm₂ hwf₁ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₂ hwf₁
  have hK₂ : Keep2 r c z st₂.data := hK₁.of_kept hk₂ (by decide +kernel) hz
  have hst₂ := hk₂ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst
  have hseedB₂ := hk₂ (by omega) (by rw [hseed]; decide +kernel) hseedB
  have hcnt₂ := hk₂ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt
  have g13₂ := regIs_reg hm₂ rfl g13
  have g14₂ := regIs_reg hm₂ rfl g14
  have g15₂ := regIs_reg hm₂ rfl g15
  have grbx₂ : Run.RegIs st₂.data .rbx (BitVec.ofNat 64 22) := regIs_lit hm₂ rfl
  have grbp₂ : Run.RegIs st₂.data .rbp (r.off 11912) := regIs_ptr hm₂ rfl
  -- b57
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) 0
  have hcnt₂' : BytesAt st₂.data.dmem (r.off 3608) ((List.range 8).map (byteOf (BitVec.ofNat 64 18))) := by
    rw [bytes_word]; exact hcnt₂
  refine blk r hp b57_in_code (by decide) run_b57 hwf₂ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₂ (k := [(.r13, .lit 18), (.rbx, .lit 22), (.rbp, .ptr 0 11912), (.r15, .ptr 0 3272),
      (.r14, .label "memcpy")]) ⟨known_lit g13₂, known_lit grbx₂, known_ptr grbp₂, known_ptr g15₂, known_label g14₂, trivial⟩ hcnt₂')
    fun st₃ hm₃ hpc₃ ↦ ?_
  refine pc_at hpc₃ ?_
  have hF₃ : r.Frame st₃.data :=
    Run.Frame.of_match r hpre hF₂ hm₃ hwf₂ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₃ : KeptBy r _ st₂.data st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep2 r c z st₃.data := hK₂.of_kept hk₃ (by decide +kernel) hz
  have hst₃ := hk₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₂
  have hseedB₃ := hk₃ (by omega) (by rw [hseed]; decide +kernel) hseedB₂
  have hcnt₃ : r.WordAt st₃.data 3608 (18 : UInt64) := by
    have := bytesAt_lit hm₃ (o := 3608) (n := 8) (v := 18) (by decide) (by decide +kernel)
      (bs := wordBytes (18 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have g12₃ : Run.RegIs st₃.data .r12 (BitVec.ofNat 64 22) := regIs_lit hm₃ rfl
  have g13₃ : Run.RegIs st₃.data .r13 (BitVec.ofNat 64 18) := regIs_lit hm₃ rfl
  have grbx₃ : Run.RegIs st₃.data .rbx (BitVec.ofNat 64 22) := regIs_lit hm₃ rfl
  have grbp₃ : Run.RegIs st₃.data .rbp (r.off 11912) := regIs_ptr hm₃ rfl
  have g14₃ : Run.RegIs st₃.data .r14 (Labels.label "memcpy").toBitVec := regIs_label hm₃ rfl
  have g15₃ : Run.RegIs st₃.data .r15 (r.off 3272) := regIs_ptr hm₃ rfl
  have grsi₃ : Run.RegIs st₃.data .rsi (BitVec.ofNat 64 40) := regIs_lit hm₃ rfl
  -- b58
  have hwf₃ := r.frame_wf hpre hF₃.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b58_in_code (by decide) run_b58 hwf₃ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₃ ⟨known_lit grsi₃, trivial⟩ trivial) fun st₄ hm₄ hpc₄ ↦ ?_
  refine pc_at (pc_false hpc₄) ?_
  have hF₄ : r.Frame st₄.data :=
    Run.Frame.of_match r hpre hF₃ hm₄ hwf₃ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₄ : KeptBy r _ st₃.data st₄.data := keptBy_of_match hpre hm₄ hwf₃
  have hK₄ : Keep2 r c z st₄.data := hK₃.of_kept hk₄ (by decide +kernel) hz
  have hst₄ := hk₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₃
  have hseedB₄ := hk₄ (by omega) (by rw [hseed]; decide +kernel) hseedB₃
  have hcnt₄ := hk₄ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₃
  have g12₄ := regIs_reg hm₄ rfl g12₃
  have g13₄ := regIs_reg hm₄ rfl g13₃
  have grbx₄ := regIs_reg hm₄ rfl grbx₃
  have grbp₄ := regIs_reg hm₄ rfl grbp₃
  have g14₄ := regIs_reg hm₄ rfl g14₃
  have g15₄ := regIs_reg hm₄ rfl g15₃
  -- b59: the address into the buffer
  have hwf₄ := r.frame_wf hpre hF₄.2.2.2 (fun _ ↦ 0) (r.pc b60Offset).toBitVec
  refine blk r hp b59_in_code (by decide) run_b59 hwf₄ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₄ ⟨known_lit g13₄, known_lit g12₄, known_ptr grbp₄, known_label g14₄, trivial⟩ trivial)
    fun st₅ hm₅ hpc₅ ↦ ?_
  have hAC₅ : r.AtCall st₅.data := Run.AtCall.of_match r hpre hF₄ hm₅ hwf₄ rfl (by decide +kernel)
  have hk₅ : KeptBy r _ st₄.data st₅.data := keptBy_of_match hpre hm₅ hwf₄
  have hK₅ : Keep2 r c z st₅.data := hK₄.of_kept hk₅ (by decide +kernel) hz
  have hadr₅ : bytesOf st₅.data.dmem (r.off 11912) 22 = nodeAdrsOf r c z := by
    have := bytesOf_of_bytesAt hK₅.2.adr
    rwa [show (nodeAdrsOf r c z).length = 22 from hadl] at this
  have hst₅ := hk₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₄
  have hseedB₅ := hk₅ (by omega) (by rw [hseed]; decide +kernel) hseedB₄
  have hcnt₅ := hk₅ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₄
  refine memcpy_then hpre hc (Keep2.callClosed c z hz) hpc₅ hAC₅ hK₅ (a := 3490) (b := 11912) (n := 22)
    (regIs_ptr hm₅ rfl) (regIs_ptr hm₅ rfl) (toNat_of_lit hm₅ rfl (by decide)) (by decide) (by decide)
    (by decide) fun m₆ hF₆ hK₆ hS₆ hkc₆ hcp ↦ ?_
  rw [hadr₅] at hcp
  have hst₆ := hkc₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₅
  have hseedB₆ := hkc₆ (by omega) (by omega) hseedB₅
  have hcnt₆ := hkc₆ (by rw [hlw]; omega) (by rw [hlw]; omega) hcnt₅
  have hbuf₆ : BytesAt m₆.dmem (r.off 3472) (r.seed ++ nodeAdrsOf r c z) :=
    BytesAt.cat hseedB₆ hcp (by rw [hseed])
  have g12₆ : Run.RegIs m₆ .r12 (BitVec.ofNat 64 22) := RegIs.of_saved hS₆ rfl (regIs_lit hm₅ rfl)
  have grbx₆ : Run.RegIs m₆ .rbx (BitVec.ofNat 64 22) := regKeep hm₅ hS₆ rfl rfl grbx₄
  have grbp₆ : Run.RegIs m₆ .rbp (r.off 11912) := RegIs.of_saved hS₆ rfl (regIs_ptr hm₅ rfl)
  have g14₆ : Run.RegIs m₆ .r14 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₆ rfl (regIs_label hm₅ rfl)
  have g15₆ : Run.RegIs m₆ .r15 (r.off 3272) := regKeep hm₅ hS₆ rfl rfl g15₄
  -- b60: the count 40
  have hwf₆ := r.frame_wf hpre hF₆.2.2.2 (fun _ ↦ 0) 0
  have hcnt₆' : BytesAt m₆.dmem (r.off 3608) ((List.range 8).map (byteOf (BitVec.ofNat 64 18))) := by
    rw [bytes_word]; exact hcnt₆
  refine blk r hp b60_in_code (by decide) run_b60 hwf₆ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₆ (k := [(.r12, .lit 22), (.rbx, .lit 22), (.rbp, .ptr 0 11912),
      (.r14, .label "memcpy"), (.r15, .ptr 0 3272)])
      ⟨known_lit g12₆, known_lit grbx₆, known_ptr grbp₆, known_label g14₆, known_ptr g15₆, trivial⟩ hcnt₆')
    fun st₇ hm₇ hpc₇ ↦ ?_
  refine pc_at ((pc_true hpc₇).trans (labelAt r hp b56_in_code rfl)) ?_
  have hF₇ : r.Frame st₇.data :=
    Run.Frame.of_match r hpre hF₆ hm₇ hwf₆ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₇ : KeptBy r _ m₆ st₇.data := keptBy_of_match hpre hm₇ hwf₆
  have hK₇ : Keep2 r c z st₇.data := hK₆.of_kept hk₇ (by decide +kernel) hz
  have hst₇ := hk₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₆
  have hbuf₇ := hk₇ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₆
  have hcnt₇ : r.WordAt st₇.data 3608 (40 : UInt64) := by
    have := bytesAt_lit hm₇ (o := 3608) (n := 8) (v := 40) (by decide) (by decide +kernel)
      (bs := wordBytes (40 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have g13₇ : Run.RegIs st₇.data .r13 (BitVec.ofNat 64 40) := regIs_lit hm₇ rfl
  have g12₇ : Run.RegIs st₇.data .r12 (BitVec.ofNat 64 22) := regIs_lit hm₇ rfl
  have grbx₇ : Run.RegIs st₇.data .rbx (BitVec.ofNat 64 22) := regIs_lit hm₇ rfl
  have grbp₇ : Run.RegIs st₇.data .rbp (r.off 11912) := regIs_ptr hm₇ rfl
  have g14₇ : Run.RegIs st₇.data .r14 (Labels.label "memcpy").toBitVec := regIs_label hm₇ rfl
  have g15₇ : Run.RegIs st₇.data .r15 (r.off 3272) := regIs_ptr hm₇ rfl
  -- b56
  have hwf₇ := r.frame_wf hpre hF₇.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b56_in_code (by decide) run_b56 hwf₇ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₇ ⟨known_lit g12₇, known_lit grbx₇, known_ptr grbp₇, trivial⟩ trivial)
    fun st₈ hm₈ hpc₈ ↦ ?_
  refine pc_at ((pc_true hpc₈).trans (labelAt r hp b64_in_code rfl)) ?_
  have hF₈ : r.Frame st₈.data :=
    Run.Frame.of_match r hpre hF₇ hm₈ hwf₇ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₈ : KeptBy r _ st₇.data st₈.data := keptBy_of_match hpre hm₈ hwf₇
  have hK₈ : Keep2 r c z st₈.data := hK₇.of_kept hk₈ (by decide +kernel) hz
  have hst₈ := hk₈ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₇
  have hbuf₈ := hk₈ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₇
  have hcnt₈ := hk₈ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₇
  have g13₈ := regIs_reg hm₈ rfl g13₇
  have g14₈ := regIs_reg hm₈ rfl g14₇
  have g15₈ := regIs_reg hm₈ rfl g15₇
  -- b64
  have hwf₈ := r.frame_wf hpre hF₈.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b64_in_code (by decide) run_b64 hwf₈ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₈ (k := []) trivial trivial) fun st₉ hm₉ hpc₉ ↦ ?_
  refine pc_at (hpc₉.trans (labelAt r hp b67_in_code rfl)) ?_
  have hF₉ : r.Frame st₉.data :=
    Run.Frame.of_match r hpre hF₈ hm₉ hwf₈ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₉ : KeptBy r _ st₈.data st₉.data := keptBy_of_match hpre hm₉ hwf₈
  have hK₉ : Keep2 r c z st₉.data := hK₈.of_kept hk₉ (by decide +kernel) hz
  have hst₉ := hk₉ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₈
  have hbuf₉ := hk₉ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₈
  have hcnt₉ := hk₉ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₈
  have g13₉ := regIs_reg hm₉ rfl g13₈
  have g14₉ := regIs_reg hm₉ rfl g14₈
  have g15₉ := regIs_reg hm₉ rfl g15₈
  have grbx₉ : Run.RegIs st₉.data .rbx (BitVec.ofNat 64 36) := regIs_lit hm₉ rfl
  have grbp₉ : Run.RegIs st₉.data .rbp (r.off 13208) := regIs_ptr hm₉ rfl
  -- b67
  have hwf₉ := r.frame_wf hpre hF₉.2.2.2 (fun _ ↦ 0) 0
  have hcnt₉' : BytesAt st₉.data.dmem (r.off 3608) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))) := by
    rw [bytes_word]; exact hcnt₉
  refine blk r hp b67_in_code (by decide) run_b67 hwf₉ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₉ (k := [(.r13, .lit 40), (.rbx, .lit 36), (.rbp, .ptr 0 13208), (.r15, .ptr 0 3272),
      (.r14, .label "memcpy")])
      ⟨known_lit g13₉, known_lit grbx₉, known_ptr grbp₉, known_ptr g15₉, known_label g14₉, trivial⟩ hcnt₉')
    fun st₁₀ hm₁₀ hpc₁₀ ↦ ?_
  refine pc_at (pc_false hpc₁₀) ?_
  have hF₁₀ : r.Frame st₁₀.data := Run.Frame.of_match r hpre hF₉ hm₁₀ hwf₉ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₁₀ : KeptBy r _ st₉.data st₁₀.data := keptBy_of_match hpre hm₁₀ hwf₉
  have hK₁₀ : Keep2 r c z st₁₀.data := hK₉.of_kept hk₁₀ (by decide +kernel) hz
  have hst₁₀ := hk₁₀ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₉
  have hbuf₁₀ := hk₁₀ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₉
  have hcnt₁₀ : r.WordAt st₁₀.data 3608 (40 : UInt64) := by
    have := bytesAt_lit hm₁₀ (o := 3608) (n := 8) (v := 40) (by decide) (by decide +kernel)
      (bs := wordBytes (40 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have grsi₁₀ : Run.RegIs st₁₀.data .rsi (BitVec.ofNat 64 76) := regIs_lit hm₁₀ rfl
  have g12₁₀ : Run.RegIs st₁₀.data .r12 (BitVec.ofNat 64 36) := regIs_lit hm₁₀ rfl
  have g13₁₀ : Run.RegIs st₁₀.data .r13 (BitVec.ofNat 64 40) := regIs_lit hm₁₀ rfl
  have grbx₁₀ : Run.RegIs st₁₀.data .rbx (BitVec.ofNat 64 36) := regIs_lit hm₁₀ rfl
  have grbp₁₀ : Run.RegIs st₁₀.data .rbp (r.off 13208) := regIs_ptr hm₁₀ rfl
  have g14₁₀ : Run.RegIs st₁₀.data .r14 (Labels.label "memcpy").toBitVec := regIs_label hm₁₀ rfl
  have g15₁₀ : Run.RegIs st₁₀.data .r15 (r.off 3272) := regIs_ptr hm₁₀ rfl
  -- b68
  have hwf₁₀ := r.frame_wf hpre hF₁₀.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b68_in_code (by decide) run_b68 hwf₁₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₀ ⟨known_lit grsi₁₀, trivial⟩ trivial) fun st₁₁ hm₁₁ hpc₁₁ ↦ ?_
  refine pc_at (pc_false hpc₁₁) ?_
  have hF₁₁ : r.Frame st₁₁.data := Run.Frame.of_match r hpre hF₁₀ hm₁₁ hwf₁₀ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₁₁ : KeptBy r _ st₁₀.data st₁₁.data := keptBy_of_match hpre hm₁₁ hwf₁₀
  have hK₁₁ : Keep2 r c z st₁₁.data := hK₁₀.of_kept hk₁₁ (by decide +kernel) hz
  have hst₁₁ := hk₁₁ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₁₀
  have hbuf₁₁ := hk₁₁ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₁₀
  have hcnt₁₁ := hk₁₁ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₁₀
  have g12₁₁ := regIs_reg hm₁₁ rfl g12₁₀
  have g13₁₁ := regIs_reg hm₁₁ rfl g13₁₀
  have grbx₁₁ := regIs_reg hm₁₁ rfl grbx₁₀
  have grbp₁₁ := regIs_reg hm₁₁ rfl grbp₁₀
  have g14₁₁ := regIs_reg hm₁₁ rfl g14₁₀
  have g15₁₁ := regIs_reg hm₁₁ rfl g15₁₀
  -- b69: the children into the buffer
  have hwf₁₁ := r.frame_wf hpre hF₁₁.2.2.2 (fun _ ↦ 0) (r.pc b70Offset).toBitVec
  refine blk r hp b69_in_code (by decide) run_b69 hwf₁₁ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₁₁ ⟨known_lit g13₁₁, known_lit g12₁₁, known_ptr grbp₁₁, known_label g14₁₁, trivial⟩ trivial)
    fun st₁₂ hm₁₂ hpc₁₂ ↦ ?_
  have hAC₁₂ : r.AtCall st₁₂.data := Run.AtCall.of_match r hpre hF₁₁ hm₁₂ hwf₁₁ rfl (by decide +kernel)
  have hk₁₂ : KeptBy r _ st₁₁.data st₁₂.data := keptBy_of_match hpre hm₁₂ hwf₁₁
  have hK₁₂ : Keep2 r c z st₁₂.data := hK₁₁.of_kept hk₁₂ (by decide +kernel) hz
  have hpr₁₂ : bytesOf st₁₂.data.dmem (r.off 13208) 36 = childrenOf r c z := by
    have := bytesOf_of_bytesAt hK₁₂.2.pair
    rwa [show (childrenOf r c z).length = 36 from hchl] at this
  have hst₁₂ := hk₁₂ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₁₁
  have hbuf₁₂ := hk₁₂ (by rw [List.length_append, hseed, hadn]; omega)
    (by rw [List.length_append, hseed, hadn]; decide +kernel) hbuf₁₁
  have hcnt₁₂ := hk₁₂ (by rw [hlw]; omega) (by rw [hlw]; decide +kernel) hcnt₁₁
  refine memcpy_then hpre hc (Keep2.callClosed c z hz) hpc₁₂ hAC₁₂ hK₁₂ (a := 3512) (b := 13208) (n := 36)
    (regIs_ptr hm₁₂ rfl) (regIs_ptr hm₁₂ rfl) (toNat_of_lit hm₁₂ rfl (by decide)) (by decide) (by decide)
    (by decide) fun m₁₃ hF₁₃ hK₁₃ hS₁₃ hkc₁₃ hcp ↦ ?_
  rw [hpr₁₂] at hcp
  have hst₁₃ := hkc₁₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₁₂
  have hbuf₁₃ : BytesAt m₁₃.dmem (r.off 3472) (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) :=
    BytesAt.cat (hkc₁₃ (by rw [List.length_append, hseed, hadn]; omega)
      (by rw [List.length_append, hseed, hadn]; omega) hbuf₁₂) hcp
      (by rw [List.length_append, hseed, hadn])
  have hcnt₁₃ := hkc₁₃ (by rw [hlw]; omega) (by rw [hlw]; omega) hcnt₁₂
  have g12₁₃ : Run.RegIs m₁₃ .r12 (BitVec.ofNat 64 36) := RegIs.of_saved hS₁₃ rfl (regIs_lit hm₁₂ rfl)
  have grbx₁₃ : Run.RegIs m₁₃ .rbx (BitVec.ofNat 64 36) := regKeep hm₁₂ hS₁₃ rfl rfl grbx₁₁
  have grbp₁₃ : Run.RegIs m₁₃ .rbp (r.off 13208) := RegIs.of_saved hS₁₃ rfl (regIs_ptr hm₁₂ rfl)
  have g14₁₃ : Run.RegIs m₁₃ .r14 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₁₃ rfl (regIs_label hm₁₂ rfl)
  have g15₁₃ : Run.RegIs m₁₃ .r15 (r.off 3272) := regKeep hm₁₂ hS₁₃ rfl rfl g15₁₁
  -- b70: the count 76
  have hwf₁₃ := r.frame_wf hpre hF₁₃.2.2.2 (fun _ ↦ 0) 0
  have hcnt₁₃' : BytesAt m₁₃.dmem (r.off 3608) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))) := by
    rw [bytes_word]; exact hcnt₁₃
  refine blk r hp b70_in_code (by decide) run_b70 hwf₁₃ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₁₃ (k := [(.r12, .lit 36), (.rbx, .lit 36), (.rbp, .ptr 0 13208),
      (.r14, .label "memcpy"), (.r15, .ptr 0 3272)])
      ⟨known_lit g12₁₃, known_lit grbx₁₃, known_ptr grbp₁₃, known_label g14₁₃, known_ptr g15₁₃, trivial⟩ hcnt₁₃')
    fun st₁₄ hm₁₄ hpc₁₄ ↦ ?_
  refine pc_at ((pc_true hpc₁₄).trans (labelAt r hp b66_in_code rfl)) ?_
  have hF₁₄ : r.Frame st₁₄.data := Run.Frame.of_match r hpre hF₁₃ hm₁₄ hwf₁₃ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₁₄ : KeptBy r _ m₁₃ st₁₄.data := keptBy_of_match hpre hm₁₄ hwf₁₃
  have hK₁₄ : Keep2 r c z st₁₄.data := hK₁₃.of_kept hk₁₄ (by decide +kernel) hz
  have hst₁₄ := hk₁₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₁₃
  have hbuf₁₄ := hk₁₄ (by rw [List.length_append, List.length_append, hseed, hadn, hchl]; omega)
    (by rw [List.length_append, List.length_append, hseed, hadn, hchl]; decide +kernel) hbuf₁₃
  have g13₁₄ : Run.RegIs st₁₄.data .r13 (BitVec.ofNat 64 76) := regIs_lit hm₁₄ rfl
  have g12₁₄ : Run.RegIs st₁₄.data .r12 (BitVec.ofNat 64 36) := regIs_lit hm₁₄ rfl
  have grbx₁₄ : Run.RegIs st₁₄.data .rbx (BitVec.ofNat 64 36) := regIs_lit hm₁₄ rfl
  have grbp₁₄ : Run.RegIs st₁₄.data .rbp (r.off 13208) := regIs_ptr hm₁₄ rfl
  have g14₁₄ : Run.RegIs st₁₄.data .r14 (Labels.label "memcpy").toBitVec := regIs_label hm₁₄ rfl
  have g15₁₄ : Run.RegIs st₁₄.data .r15 (r.off 3272) := regIs_ptr hm₁₄ rfl
  -- b66
  have hwf₁₄ := r.frame_wf hpre hF₁₄.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b66_in_code (by decide) run_b66 hwf₁₄ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₄ ⟨known_lit g12₁₄, known_lit grbx₁₄, known_ptr grbp₁₄, trivial⟩ trivial)
    fun st₁₅ hm₁₅ hpc₁₅ ↦ ?_
  refine pc_at ((pc_true hpc₁₅).trans (labelAt r hp b74_in_code rfl)) ?_
  have hF₁₅ : r.Frame st₁₅.data := Run.Frame.of_match r hpre hF₁₄ hm₁₅ hwf₁₄ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₁₅ : KeptBy r _ st₁₄.data st₁₅.data := keptBy_of_match hpre hm₁₅ hwf₁₄
  have hK₁₅ : Keep2 r c z st₁₅.data := hK₁₄.of_kept hk₁₅ (by decide +kernel) hz
  exact cont _ ⟨hF₁₅, hK₁₅, hz, regIs_reg hm₁₅ rfl g15₁₄, regIs_reg hm₁₅ rfl g14₁₄,
    regIs_reg hm₁₅ rfl g13₁₄,
    hk₁₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₁₄,
    hk₁₅ (by rw [List.length_append, List.length_append, hseed, hadn, hchl]; omega)
      (by rw [List.length_append, List.length_append, hseed, hadn, hchl]; decide +kernel) hbuf₁₄⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
