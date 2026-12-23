module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlA

/-!
# A level's hasher (x86-64)

From `N1` at `b41` (hasher A zero): the seed copied into the buffer (`b41`), the address (`b49`,
`memcpy` of 22 bytes) and the children (`b58`, `memcpy` of 40 bytes) appended, the counts through
`b50` and `b59`, the dead `keccak_f` paths skipped (the buffer's length is 20, 42, 82: never
136): `N2` at `b63` with the buffer `seed | address | children` (**`node_fill`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b63`**: the hasher's state zero, its buffer the 82 bytes `seed | address | children`,
R15 `memcpy`, R12 hasher A, R13 the length 82. -/
structure N2 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep1 r c z m
  hz : z < 10
  r15 : Run.RegIs m .r15 (Labels.label "memcpy").toBitVec
  r12 : Run.RegIs m .r12 (r.off 9944)
  r13 : Run.RegIs m .r13 (BitVec.ofNat 64 82)
  st : BytesAt m.dmem (r.off 9944) (List.replicate 200 0)
  buf : BytesAt m.dmem (r.off 10144) (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)

/-- **The hasher while it fills**: the state zero, the buffer `P` of length `n` in its place. -/
structure Fill (r : Run) (c z n : Nat) (P : List UInt8) (m : MachineData) : Prop where
  hz : z < 10
  keep : Keep1 r c z m
  st : BytesAt m.dmem (r.off 9944) (List.replicate 200 0)
  buf : BytesAt m.dmem (r.off 10144) P
  cnt : r.WordAt m 10280 n.toUInt64

/-- **The hasher through a step** whose literal state writes neither its state, its buffer nor
the kept bytes, the count then `n'`. -/
theorem Fill.kept {r : Run} {c z n n' : Nat} {P : List UInt8} {m m' : MachineData} {S : SState}
    (h : Fill r c z n P m) (hk : KeptBy r S m m') (hok : keepOK1 S = true)
    (hs : Run.noWriteIn S 9944 200 = true) (hb : Run.noWriteIn S 10144 P.length = true)
    (hP : P.length ≤ 136) (hcnt : r.WordAt m' 10280 n'.toUInt64) : Fill r c z n' P m' :=
  ⟨h.hz, h.keep.of_kept hk hok h.hz, hk (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; exact hs) h.st, hk (by omega) hb h.buf, hcnt⟩

/-- **The hasher through a call** that changes only `a .. a + len`. -/
theorem Fill.call {r : Run} {c z n : Nat} {P : List UInt8} {m₁ m₂ : MachineData} {a len : Nat}
    (h : Fill r c z n P m₁) (hK : Keep1 r c z m₂) (hkc : KC r m₁ m₂ a len)
    (h1 : 10144 ≤ a ∨ a + len ≤ 9944) (h2 : 10144 + P.length ≤ a ∨ a + len ≤ 10144)
    (h3 : 10288 ≤ a ∨ a + len ≤ 10280) (hP : P.length ≤ 136) : Fill r c z n P m₂ := by
  have hlw := NativeRustc.length_wordBytes
  exact ⟨h.hz, hK, hkc (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; omega) h.st, hkc (by omega) h2 h.buf,
    hkc (by rw [hlw]; omega) (by rw [hlw]; omega) h.cnt⟩

end

public section

variable [Host] {r : Run}

/-- **The hasher's fill**: from `N1 r c z` at `b41`, `N2 r c z` at `b63`. -/
theorem node_fill (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : N1 r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N2 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b63Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b41Offset⟩ := by
  obtain ⟨hF, hK, hz, hL, hz344⟩ := h
  have hc16 := hK.1.1.hc
  have hseed := length_seed r
  have hadl := length_forsNodeAdrs r.idx c (z + 1) (leafOf r c >>> (z + 1))
  have hadn : (nodeAdrsOf r c z).length = 22 := hadl
  have hchl := length_childrenOf r hc16 hz
  have hlw := NativeRustc.length_wordBytes
  -- b41: `PK.seed` into the buffer, the count 20
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have h2336 : BytesAt m.dmem (r.off 10280) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    have e : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 := by native_decide
    rw [e]
    have := zeros_at hz344 336 8 (by omega)
    rwa [Run.off_add] at this
  refine blk r hp b41_in_code (by native_decide) run_b41 hwf (fun _ h ↦ nomatch h)
    (match_litS hpre hF (k := [(.rbx, .ptr 0 10144)]) ⟨known_ptr hL.rbx, trivial⟩ h2336)
    fun st₁ hm₁ hpc₁ ↦ ?_
  refine pc_at ((pc_true hpc₁).trans (labelAt r hp b44_in_code rfl)) ?_
  have hF₁ : r.Frame st₁.data :=
    Run.Frame.of_match r hpre hF hm₁ hwf rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hseedB : BytesAt st₁.data.dmem (r.off 10144) r.seed := by
    have hs : BytesAt m.dmem (r.off 40) r.seed := take_of_bytesAt hK.1.1.inputs.1 20
    refine copy20' hm₁ (b := r.base) (sz := 16944) (o := 10144) rfl (by native_decide) (v1 := .load 0 40 8)
      (v2 := .load 0 48 8) (v3 := .load 0 56 4) (by native_decide) (by native_decide)
      (by native_decide) hseed ?_ ?_ ?_
    · exact bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 40) hs (d := 0) (n := 8) (by omega) (by omega)
    · exact bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 40) hs (d := 8) (n := 8) (by omega) (by omega)
    · have := bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 40) hs (d := 16) (n := 4) (by omega) (by omega)
      rwa [List.take_of_length_le (by simp [hseed])] at this
  have hcnt : r.WordAt st₁.data 10280 (20 : UInt64) := by
    have := bytesAt_lit hm₁ (o := 10280) (n := 8) (v := 20) (by native_decide) (by native_decide)
      (bs := wordBytes (20 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have hf₁ : Fill r c z 20 r.seed st₁.data :=
    ⟨hz, hK.of_kept hk₁ (by native_decide) hz,
      hk₁ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide)
        (by have := take_of_bytesAt hz344 200
            rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this),
      hseedB, hcnt⟩
  have g12 := regIs_reg hm₁ rfl hL.r15
  have g13 := regIs_reg hm₁ rfl hL.r12
  have grbx : Run.RegIs st₁.data .r13 (BitVec.ofNat 64 20) := regIs_lit hm₁ rfl
  -- b44
  have hwf₁ := r.frame_wf hpre hF₁.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b44_in_code (by native_decide) run_b44 hwf₁ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁ (k := []) trivial trivial) fun st₂ hm₂ hpc₂ ↦ ?_
  refine pc_at (hpc₂.trans (labelAt r hp b47_in_code rfl)) ?_
  have hF₂ : r.Frame st₂.data :=
    Run.Frame.of_match r hpre hF₁ hm₂ hwf₁ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₂ : KeptBy r _ st₁.data st₂.data := keptBy_of_match hpre hm₂ hwf₁
  have hf₂ : Fill r c z 20 r.seed st₂.data :=
    hf₁.kept hk₂ (by native_decide) (by native_decide) (by rw [hseed]; native_decide) (by omega)
      (hk₂ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₁.cnt)
  have g12 := regIs_reg hm₂ rfl g12
  have g13 := regIs_reg hm₂ rfl g13
  have grbx := regIs_reg hm₂ rfl grbx
  have gr14 : Run.RegIs st₂.data .r14 (BitVec.ofNat 64 22) := regIs_lit hm₂ rfl
  have gr15 : Run.RegIs st₂.data .rbx (r.off 168) := regIs_ptr hm₂ rfl
  -- b47
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b47_in_code (by native_decide) run_b47 hwf₂ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₂ ⟨known_lit grbx, known_lit gr14, trivial⟩ trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  refine pc_at (pc_false hpc₃) ?_
  have hF₃ : r.Frame st₃.data :=
    Run.Frame.of_match r hpre hF₂ hm₃ hwf₂ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₃ : KeptBy r _ st₂.data st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hf₃ : Fill r c z 20 r.seed st₃.data :=
    hf₂.kept hk₃ (by native_decide) (by native_decide) (by rw [hseed]; native_decide) (by omega)
      (hk₃ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₂.cnt)
  have g12 := regIs_reg hm₃ rfl g12
  have g13 := regIs_reg hm₃ rfl g13
  have grbx : Run.RegIs st₃.data .r13 (BitVec.ofNat 64 20) := regIs_lit hm₃ rfl
  have gr14 : Run.RegIs st₃.data .r14 (BitVec.ofNat 64 22) := regIs_lit hm₃ rfl
  have gr15 := regIs_reg hm₃ rfl gr15
  have grsi : Run.RegIs st₃.data .rsi (BitVec.ofNat 64 42) := regIs_lit hm₃ rfl
  have grbp : Run.RegIs st₃.data .rbp (BitVec.ofNat 64 22) := regIs_lit hm₃ rfl
  -- b48
  have hwf₃ := r.frame_wf hpre hF₃.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b48_in_code (by native_decide) run_b48 hwf₃ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₃ ⟨known_lit grsi, trivial⟩ trivial) fun st₄ hm₄ hpc₄ ↦ ?_
  refine pc_at (pc_false hpc₄) ?_
  have hF₄ : r.Frame st₄.data :=
    Run.Frame.of_match r hpre hF₃ hm₄ hwf₃ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₄ : KeptBy r _ st₃.data st₄.data := keptBy_of_match hpre hm₄ hwf₃
  have hf₄ : Fill r c z 20 r.seed st₄.data :=
    hf₃.kept hk₄ (by native_decide) (by native_decide) (by rw [hseed]; native_decide) (by omega)
      (hk₄ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₃.cnt)
  have g12 := regIs_reg hm₄ rfl g12
  have g13 := regIs_reg hm₄ rfl g13
  have grbx := regIs_reg hm₄ rfl grbx
  have gr14 := regIs_reg hm₄ rfl gr14
  have gr15 := regIs_reg hm₄ rfl gr15
  have grbp := regIs_reg hm₄ rfl grbp
  -- b49: the address into the buffer
  have hwf₄ := r.frame_wf hpre hF₄.2.2.2 (fun _ ↦ 0) (r.pc b50Offset).toBitVec
  refine blk r hp b49_in_code (by native_decide) run_b49 hwf₄ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₄ ⟨known_lit grbx, known_ptr gr15, known_lit grbp, known_label g12, trivial⟩ trivial)
    fun st₅ hm₅ hpc₅ ↦ ?_
  have hAC₅ : r.AtCall st₅.data := Run.AtCall.of_match r hpre hF₄ hm₅ hwf₄ rfl (by native_decide)
  have hk₅ : KeptBy r _ st₄.data st₅.data := keptBy_of_match hpre hm₅ hwf₄
  have hf₅ : Fill r c z 20 r.seed st₅.data :=
    hf₄.kept hk₅ (by native_decide) (by native_decide) (by rw [hseed]; native_decide) (by omega)
      (hk₅ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₄.cnt)
  have hadr₅ : bytesOf st₅.data.dmem (r.off 168) 22 = nodeAdrsOf r c z := by
    have := bytesOf_of_bytesAt hf₅.keep.2.adr
    rwa [show (nodeAdrsOf r c z).length = 22 from hadl] at this
  refine memcpy_then hpre hc (Keep1.callClosed c z hz) hpc₅ hAC₅ hf₅.keep (a := 10164) (b := 168) (n := 22)
    (regIs_ptr hm₅ rfl) (regIs_ptr hm₅ rfl) (toNat_of_lit hm₅ rfl (by native_decide)) (by native_decide) (by native_decide)
    (by native_decide) fun m₆ hF₆ hK₆ hS₆ hkc₆ hcp ↦ ?_
  rw [hadr₅] at hcp
  have hf₆ : Fill r c z 20 r.seed m₆ := hf₅.call hK₆ hkc₆ (by omega) (by omega) (by omega) (by omega)
  have hbuf₆ : BytesAt m₆.dmem (r.off 10144) (r.seed ++ nodeAdrsOf r c z) :=
    BytesAt.cat hf₆.buf hcp (by rw [hseed])
  have g12 : Run.RegIs m₆ .r15 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₆ rfl (regIs_label hm₅ rfl)
  have g13 := regKeep hm₅ hS₆ rfl rfl g13
  have grbp : Run.RegIs m₆ .rbp (BitVec.ofNat 64 22) := RegIs.of_saved hS₆ rfl (regIs_lit hm₅ rfl)
  have gr14 := regKeep hm₅ hS₆ rfl rfl gr14
  have gr15 : Run.RegIs m₆ .rbx (r.off 168) := RegIs.of_saved hS₆ rfl (regIs_ptr hm₅ rfl)
  -- b50: the count 42
  have hwf₆ := r.frame_wf hpre hF₆.2.2.2 (fun _ ↦ 0) 0
  have hcnt₆' : BytesAt m₆.dmem (r.off 10280) ((List.range 8).map (byteOf (BitVec.ofNat 64 20))) := by
    rw [bytes_word]; exact hf₆.cnt
  refine blk r hp b50_in_code (by native_decide) run_b50 hwf₆ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₆ (k := [(.rbp, .lit 22)]) ⟨known_lit grbp, trivial⟩ hcnt₆')
    fun st₇ hm₇ hpc₇ ↦ ?_
  refine pc_at ((pc_true hpc₇).trans (labelAt r hp b46_in_code rfl)) ?_
  have hF₇ : r.Frame st₇.data :=
    Run.Frame.of_match r hpre hF₆ hm₇ hwf₆ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₇ : KeptBy r _ m₆ st₇.data := keptBy_of_match hpre hm₇ hwf₆
  have hcnt₇ : r.WordAt st₇.data 10280 (42 : UInt64) := by
    have := bytesAt_lit hm₇ (o := 10280) (n := 8) (v := 42) (by native_decide) (by native_decide)
      (bs := wordBytes (42 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have hlb₆ : (r.seed ++ nodeAdrsOf r c z).length = 42 := by rw [List.length_append, hseed, hadn]
  have hf₇ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₇.data :=
    ⟨hz, hf₆.keep.of_kept hk₇ (by native_decide) hz,
      hk₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hf₆.st,
      hk₇ (by rw [hlb₆]; omega) (by rw [hlb₆]; native_decide) hbuf₆, hcnt₇⟩
  have g12 := regIs_reg hm₇ rfl g12
  have g13 := regIs_reg hm₇ rfl g13
  have grbx : Run.RegIs st₇.data .r13 (BitVec.ofNat 64 42) := regIs_lit hm₇ rfl
  have grbp : Run.RegIs st₇.data .rbp (BitVec.ofNat 64 22) := regIs_lit hm₇ rfl
  have gr14 := regIs_reg hm₇ rfl gr14
  have gr15 := regIs_reg hm₇ rfl gr15
  -- b46
  have hwf₇ := r.frame_wf hpre hF₇.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b46_in_code (by native_decide) run_b46 hwf₇ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₇ ⟨known_lit gr14, known_lit grbp, trivial⟩ trivial) fun st₈ hm₈ hpc₈ ↦ ?_
  refine pc_at ((pc_true hpc₈).trans (labelAt r hp b54_in_code rfl)) ?_
  have hF₈ : r.Frame st₈.data :=
    Run.Frame.of_match r hpre hF₇ hm₈ hwf₇ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₈ : KeptBy r _ st₇.data st₈.data := keptBy_of_match hpre hm₈ hwf₇
  have hf₈ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₈.data :=
    hf₇.kept hk₈ (by native_decide) (by native_decide) (by rw [hlb₆]; native_decide) (by omega)
      (hk₈ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₇.cnt)
  have g12 := regIs_reg hm₈ rfl g12
  have g13 := regIs_reg hm₈ rfl g13
  have grbx := regIs_reg hm₈ rfl grbx
  -- b54
  have hwf₈ := r.frame_wf hpre hF₈.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b54_in_code (by native_decide) run_b54 hwf₈ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₈ (k := []) trivial trivial) fun st₉ hm₉ hpc₉ ↦ ?_
  refine pc_at (hpc₉.trans (labelAt r hp b56_in_code rfl)) ?_
  have hF₉ : r.Frame st₉.data :=
    Run.Frame.of_match r hpre hF₈ hm₉ hwf₈ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₉ : KeptBy r _ st₈.data st₉.data := keptBy_of_match hpre hm₉ hwf₈
  have hf₉ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₉.data :=
    hf₈.kept hk₉ (by native_decide) (by native_decide) (by rw [hlb₆]; native_decide) (by omega)
      (hk₉ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₈.cnt)
  have g12 := regIs_reg hm₉ rfl g12
  have g13 := regIs_reg hm₉ rfl g13
  have grbx := regIs_reg hm₉ rfl grbx
  have gr14 : Run.RegIs st₉.data .r14 (BitVec.ofNat 64 40) := regIs_lit hm₉ rfl
  have gr15 : Run.RegIs st₉.data .rbx (r.off 14488) := regIs_ptr hm₉ rfl
  -- b56
  have hwf₉ := r.frame_wf hpre hF₉.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b56_in_code (by native_decide) run_b56 hwf₉ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₉ ⟨known_lit grbx, known_lit gr14, trivial⟩ trivial) fun st₁₀ hm₁₀ hpc₁₀ ↦ ?_
  refine pc_at (pc_false hpc₁₀) ?_
  have hF₁₀ : r.Frame st₁₀.data :=
    Run.Frame.of_match r hpre hF₉ hm₁₀ hwf₉ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₁₀ : KeptBy r _ st₉.data st₁₀.data := keptBy_of_match hpre hm₁₀ hwf₉
  have hf₁₀ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₁₀.data :=
    hf₉.kept hk₁₀ (by native_decide) (by native_decide) (by rw [hlb₆]; native_decide) (by omega)
      (hk₁₀ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₉.cnt)
  have g12 := regIs_reg hm₁₀ rfl g12
  have g13 := regIs_reg hm₁₀ rfl g13
  have grbx : Run.RegIs st₁₀.data .r13 (BitVec.ofNat 64 42) := regIs_lit hm₁₀ rfl
  have gr14 : Run.RegIs st₁₀.data .r14 (BitVec.ofNat 64 40) := regIs_lit hm₁₀ rfl
  have gr15 := regIs_reg hm₁₀ rfl gr15
  have grsi : Run.RegIs st₁₀.data .rsi (BitVec.ofNat 64 82) := regIs_lit hm₁₀ rfl
  have grbp : Run.RegIs st₁₀.data .rbp (BitVec.ofNat 64 40) := regIs_lit hm₁₀ rfl
  -- b57
  have hwf₁₀ := r.frame_wf hpre hF₁₀.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b57_in_code (by native_decide) run_b57 hwf₁₀ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₀ ⟨known_lit grsi, trivial⟩ trivial) fun st₁₁ hm₁₁ hpc₁₁ ↦ ?_
  refine pc_at (pc_false hpc₁₁) ?_
  have hF₁₁ : r.Frame st₁₁.data :=
    Run.Frame.of_match r hpre hF₁₀ hm₁₁ hwf₁₀ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₁₁ : KeptBy r _ st₁₀.data st₁₁.data := keptBy_of_match hpre hm₁₁ hwf₁₀
  have hf₁₁ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₁₁.data :=
    hf₁₀.kept hk₁₁ (by native_decide) (by native_decide) (by rw [hlb₆]; native_decide) (by omega)
      (hk₁₁ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₁₀.cnt)
  have g12 := regIs_reg hm₁₁ rfl g12
  have g13 := regIs_reg hm₁₁ rfl g13
  have grbx := regIs_reg hm₁₁ rfl grbx
  have gr14 := regIs_reg hm₁₁ rfl gr14
  have gr15 := regIs_reg hm₁₁ rfl gr15
  have grbp := regIs_reg hm₁₁ rfl grbp
  -- b58: the children into the buffer
  have hwf₁₁ := r.frame_wf hpre hF₁₁.2.2.2 (fun _ ↦ 0) (r.pc b59Offset).toBitVec
  refine blk r hp b58_in_code (by native_decide) run_b58 hwf₁₁ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₁₁ ⟨known_lit grbx, known_ptr gr15, known_lit grbp, known_label g12, trivial⟩ trivial)
    fun st₁₂ hm₁₂ hpc₁₂ ↦ ?_
  have hAC₁₂ : r.AtCall st₁₂.data := Run.AtCall.of_match r hpre hF₁₁ hm₁₂ hwf₁₁ rfl (by native_decide)
  have hk₁₂ : KeptBy r _ st₁₁.data st₁₂.data := keptBy_of_match hpre hm₁₂ hwf₁₁
  have hf₁₂ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) st₁₂.data :=
    hf₁₁.kept hk₁₂ (by native_decide) (by native_decide) (by rw [hlb₆]; native_decide) (by omega)
      (hk₁₂ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₁₁.cnt)
  have hpr₁₂ : bytesOf st₁₂.data.dmem (r.off 14488) 40 = childrenOf r c z := by
    have := bytesOf_of_bytesAt hf₁₂.keep.2.pair
    rwa [show (childrenOf r c z).length = 40 from hchl] at this
  refine memcpy_then hpre hc (Keep1.callClosed c z hz) hpc₁₂ hAC₁₂ hf₁₂.keep (a := 10186) (b := 14488) (n := 40)
    (regIs_ptr hm₁₂ rfl) (regIs_ptr hm₁₂ rfl) (toNat_of_lit hm₁₂ rfl (by native_decide)) (by native_decide) (by native_decide)
    (by native_decide) fun m₁₃ hF₁₃ hK₁₃ hS₁₃ hkc₁₃ hcp ↦ ?_
  rw [hpr₁₂] at hcp
  have hf₁₃ : Fill r c z 42 (r.seed ++ nodeAdrsOf r c z) m₁₃ :=
    hf₁₂.call hK₁₃ hkc₁₃ (by omega) (by rw [hlb₆]; omega) (by omega) (by rw [hlb₆]; omega)
  have hbuf₁₃ : BytesAt m₁₃.dmem (r.off 10144) (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) :=
    BytesAt.cat hf₁₃.buf hcp (by rw [hlb₆])
  have g12 : Run.RegIs m₁₃ .r15 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₁₃ rfl (regIs_label hm₁₂ rfl)
  have g13 := regKeep hm₁₂ hS₁₃ rfl rfl g13
  have grbp : Run.RegIs m₁₃ .rbp (BitVec.ofNat 64 40) := RegIs.of_saved hS₁₃ rfl (regIs_lit hm₁₂ rfl)
  have gr14 := regKeep hm₁₂ hS₁₃ rfl rfl gr14
  have gr15 : Run.RegIs m₁₃ .rbx (r.off 14488) := RegIs.of_saved hS₁₃ rfl (regIs_ptr hm₁₂ rfl)
  -- b59: the count 82
  have hwf₁₃ := r.frame_wf hpre hF₁₃.2.2.2 (fun _ ↦ 0) 0
  have hcnt₁₃' : BytesAt m₁₃.dmem (r.off 10280) ((List.range 8).map (byteOf (BitVec.ofNat 64 42))) := by
    rw [bytes_word]; exact hf₁₃.cnt
  refine blk r hp b59_in_code (by native_decide) run_b59 hwf₁₃ (fun _ h ↦ nomatch h)
    (match_litS hpre hF₁₃ (k := [(.rbp, .lit 40)]) ⟨known_lit grbp, trivial⟩ hcnt₁₃')
    fun st₁₄ hm₁₄ hpc₁₄ ↦ ?_
  refine pc_at ((pc_true hpc₁₄).trans (labelAt r hp b55_in_code rfl)) ?_
  have hF₁₄ : r.Frame st₁₄.data :=
    Run.Frame.of_match r hpre hF₁₃ hm₁₄ hwf₁₃ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₁₄ : KeptBy r _ m₁₃ st₁₄.data := keptBy_of_match hpre hm₁₄ hwf₁₃
  have hTl : (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z).length = 82 := by
    rw [List.length_append, List.length_append, hseed, hadn, hchl]
  have hcnt₁₄ : r.WordAt st₁₄.data 10280 (82 : UInt64) := by
    have := bytesAt_lit hm₁₄ (o := 10280) (n := 8) (v := 82) (by native_decide) (by native_decide)
      (bs := wordBytes (82 : UInt64)) (by rw [← bytes_word]; rfl)
    exact this
  have hf₁₄ : Fill r c z 82 (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) st₁₄.data :=
    ⟨hz, hf₁₃.keep.of_kept hk₁₄ (by native_decide) hz,
      hk₁₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hf₁₃.st,
      hk₁₄ (by rw [hTl]; omega) (by rw [hTl]; native_decide) hbuf₁₃, hcnt₁₄⟩
  have g12 := regIs_reg hm₁₄ rfl g12
  have g13 := regIs_reg hm₁₄ rfl g13
  have grbx : Run.RegIs st₁₄.data .r13 (BitVec.ofNat 64 82) := regIs_lit hm₁₄ rfl
  have grbp : Run.RegIs st₁₄.data .rbp (BitVec.ofNat 64 40) := regIs_lit hm₁₄ rfl
  have gr14 := regIs_reg hm₁₄ rfl gr14
  -- b55
  have hwf₁₄ := r.frame_wf hpre hF₁₄.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b55_in_code (by native_decide) run_b55 hwf₁₄ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₁₄ ⟨known_lit gr14, known_lit grbp, trivial⟩ trivial) fun st₁₅ hm₁₅ hpc₁₅ ↦ ?_
  refine pc_at ((pc_true hpc₁₅).trans (labelAt r hp b63_in_code rfl)) ?_
  have hF₁₅ : r.Frame st₁₅.data :=
    Run.Frame.of_match r hpre hF₁₄ hm₁₅ hwf₁₄ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₁₅ : KeptBy r _ st₁₄.data st₁₅.data := keptBy_of_match hpre hm₁₅ hwf₁₄
  have hf₁₅ : Fill r c z 82 (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) st₁₅.data :=
    hf₁₄.kept hk₁₅ (by native_decide) (by native_decide) (by rw [hTl]; native_decide) (by omega)
      (hk₁₅ (by rw [hlw]; omega) (by rw [hlw]; native_decide) hf₁₄.cnt)
  exact cont _ ⟨hF₁₅, hf₁₅.keep, hz, regIs_reg hm₁₅ rfl g12, regIs_reg hm₁₅ rfl g13,
    regIs_reg hm₁₅ rfl grbx, hf₁₅.st, hf₁₅.buf⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
