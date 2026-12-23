module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlB

/-!
# A level's inlined `finalize` (x86-64)

From `N2` at `b63` (the buffer `T = seed | address | children`, the state zero): the state copied
to `768` (`memcpy`), the final block built at `9144` (`memset` of 136 bytes, `memcpy` of the 82
bytes of `T`, the padding XORed in, `b67`), its 17 lanes XORed into the copy and `keccak_f`: the
first 20 bytes of the permuted state are the level's `th` (**`node_hash`**, `N3` at `b68`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b68`**: the permuted state at `768`, the registers the level keeps (the others are
reloaded from the frame). -/
structure N3 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep1 r c z m
  hz : z < 10
  r15 : Run.RegIs m .r15 (Labels.label "memcpy").toBitVec
  r12 : Run.RegIs m .r12 (r.off 9944)
  rbx : Run.RegIs m .rbx (r.off 10144)
  rbp : Run.RegIs m .rbp (Labels.label "memset").toBitVec
  out : BytesAt m.dmem (r.off 768) (keccakF (xorBlock (List.replicate 200 0)
    (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))))

end

public section

variable [Host] {r : Run}

/-- **The level's hash**: from `N2 r c z` at `b63`, `N3 r c z` at `b68`. -/
theorem node_hash (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : N2 r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N3 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b68Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b63Offset⟩ := by
  obtain ⟨hF, hK, hz, h12, h13, hbx, hst, hbuf⟩ := h
  have hc16 := hK.1.1.hc
  have hseed := length_seed r
  have hadn : (nodeAdrsOf r c z).length = 22 := length_forsNodeAdrs _ _ _ _
  have hchl := length_childrenOf r hc16 hz
  have hTl : (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z).length = 82 := by
    rw [List.length_append, List.length_append, hseed, hadn, hchl]
  -- b63: the state's copy
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b64Offset).toBitVec
  refine blk r hp b63_in_code (by native_decide) run_b63 hwf (fun _ _ ↦ rfl)
    (match_frameS hpre hF ⟨known_label h12, trivial⟩ trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hAC₁ : r.AtCall st₁.data := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by native_decide)
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hK₁ : Keep1 r c z st₁.data := hK.of_kept hk₁ (by native_decide) hz
  have hst₁ := hk₁ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hst
  have hbuf₁ := hk₁ (by rw [hTl]; omega) (by rw [hTl]; native_decide) hbuf
  have hz200 : bytesOf st₁.data.dmem (r.off 9944) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hst₁
    rwa [List.length_replicate] at this
  refine memcpy_then hpre hc (Keep1.callClosed c z hz) hpc₁ hAC₁ hK₁ (a := 768) (b := 9944) (n := 200)
    (regIs_ptr hm₁ rfl) (regIs_via hm₁ rfl h13) (toNat_of_lit hm₁ rfl (by native_decide)) (by native_decide) (by native_decide)
    (by native_decide) fun m₂ hF₂ hK₂ hS₂ hkc₂ hcp ↦ ?_
  rw [hz200] at hcp
  have hst₂ := hkc₂ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₁
  have hbuf₂ := hkc₂ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₁
  have g12 : Run.RegIs m₂ .r15 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₂ rfl (regIs_label hm₁ rfl)
  have g13 := regKeep hm₁ hS₂ rfl rfl h13
  have gbx := regKeep hm₁ hS₂ rfl rfl hbx
  have grbp : Run.RegIs m₂ .r14 (r.off 768) := RegIs.of_saved hS₂ rfl (regIs_ptr hm₁ rfl)
  -- b64
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b64_in_code (by native_decide) run_b64 hwf₂ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₂ ⟨known_lit gbx, trivial⟩ trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  refine pc_at (pc_false hpc₃) ?_
  have hF₃ : r.Frame st₃.data :=
    Run.Frame.of_match r hpre hF₂ hm₃ hwf₂ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by native_decide))))
  have hk₃ : KeptBy r _ m₂ st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep1 r c z st₃.data := hK₂.of_kept hk₃ (by native_decide) hz
  have hst₃ := hk₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hst₂
  have hbuf₃ := hk₃ (by rw [hTl]; omega) (by rw [hTl]; native_decide) hbuf₂
  have hcp₃ := hk₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hcp
  have g12₃ := regIs_reg hm₃ rfl g12
  have g13₃ := regIs_reg hm₃ rfl g13
  have gbx₃ : Run.RegIs st₃.data .r13 (BitVec.ofNat 64 82) := regIs_lit hm₃ rfl
  have grbp₃ := regIs_reg hm₃ rfl grbp
  -- b65: the final block's zeros
  have hwf₃ := r.frame_wf hpre hF₃.2.2.2 (fun _ ↦ 0) (r.pc b66Offset).toBitVec
  refine blk r hp b65_in_code (by native_decide) run_b65 hwf₃ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₃ (k := []) trivial trivial) fun st₄ hm₄ hpc₄ ↦ ?_
  have hAC₄ : r.AtCall st₄.data := Run.AtCall.of_match r hpre hF₃ hm₄ hwf₃ rfl (by native_decide)
  have hk₄ : KeptBy r _ st₃.data st₄.data := keptBy_of_match hpre hm₄ hwf₃
  have hK₄ : Keep1 r c z st₄.data := hK₃.of_kept hk₄ (by native_decide) hz
  have hst₄ := hk₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hst₃
  have hbuf₄ := hk₄ (by rw [hTl]; omega) (by rw [hTl]; native_decide) hbuf₃
  have hcp₄ := hk₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hcp₃
  refine memset_then hpre hc (Keep1.callClosed c z hz) hpc₄ hAC₄ hK₄ (a := 9144) (n := 136)
    (regIs_ptr hm₄ rfl) (toNat_of_lit hm₄ rfl (by native_decide)) (toNat_of_lit hm₄ rfl (by native_decide))
    (by native_decide) fun m₅ hF₅ hK₅ hS₅ hkc₅ hzr ↦ ?_
  have hst₅ := hkc₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₄
  have hbuf₅ := hkc₅ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₄
  have hcp₅ := hkc₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hcp₄
  have g12₅ := regKeep hm₄ hS₅ rfl rfl g12₃
  have g13₅ := regKeep hm₄ hS₅ rfl rfl g13₃
  have gbx₅ := regKeep hm₄ hS₅ rfl rfl gbx₃
  have grbp₅ := regKeep hm₄ hS₅ rfl rfl grbp₃
  have g14₅ : Run.RegIs m₅ .rbp (Labels.label "memset").toBitVec := RegIs.of_saved hS₅ rfl (regIs_label hm₄ rfl)
  have grb15 : Run.RegIs m₅ .rbx (r.off 9144) := RegIs.of_saved hS₅ rfl (regIs_ptr hm₄ rfl)
  -- b66: the buffer's bytes into the final block
  have hwf₅ := r.frame_wf hpre hF₅.2.2.2 (fun _ ↦ 0) (r.pc b67Offset).toBitVec
  refine blk r hp b66_in_code (by native_decide) run_b66 hwf₅ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₅ ⟨known_ptr grb15, known_lit gbx₅, known_label g12₅, trivial⟩ trivial)
    fun st₆ hm₆ hpc₆ ↦ ?_
  have hAC₆ : r.AtCall st₆.data := Run.AtCall.of_match r hpre hF₅ hm₆ hwf₅ rfl (by native_decide)
  have hk₆ : KeptBy r _ m₅ st₆.data := keptBy_of_match hpre hm₆ hwf₅
  have hK₆ : Keep1 r c z st₆.data := hK₅.of_kept hk₆ (by native_decide) hz
  have hcp₆ := hk₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hcp₅
  have hbuf₆ := hk₆ (by rw [hTl]; omega) (by rw [hTl]; native_decide) hbuf₅
  have hzr₆ := hk₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; native_decide) hzr
  have hbo : bytesOf st₆.data.dmem (r.off 10144) 82 = r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z := by
    have := bytesOf_of_bytesAt hbuf₆
    rwa [hTl] at this
  refine memcpy_then hpre hc (Keep1.callClosed c z hz) hpc₆ hAC₆ hK₆ (a := 9144) (b := 10144) (n := 82)
    (regIs_ptr hm₆ rfl) (regIs_ptr hm₆ rfl) (toNat_of_lit hm₆ rfl (by native_decide)) (by native_decide) (by native_decide)
    (by native_decide) fun m₇ hF₇ hK₇ hS₇ hkc₇ hcpT ↦ ?_
  rw [hbo] at hcpT
  have hcp₇ := hkc₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hcp₆
  have hbuf₇ := hkc₇ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₆
  have hz60 : BytesAt m₇.dmem (r.off 9226) (List.replicate (136 - 82) 0) := by
    have := zeros_at hzr₆ 82 54 (by omega)
    rw [Run.off_add] at this
    exact hkc₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) this
  have hblk : BytesAt m₇.dmem (r.off 9144)
      ((r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) ++ List.replicate (136 - 82) 0) :=
    BytesAt.cat hcpT hz60 (by rw [hTl])
  have g12₇ : Run.RegIs m₇ .r15 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₇ rfl (regIs_label hm₆ rfl)
  have g13₇ := regKeep hm₆ hS₇ rfl rfl g13₅
  have g14₇ := regKeep hm₆ hS₇ rfl rfl g14₅
  have g15₇ : Run.RegIs m₇ .rbx (r.off 10144) := RegIs.of_saved hS₇ rfl (regIs_ptr hm₆ rfl)
  have gbx₇ : Run.RegIs m₇ .r13 (BitVec.ofNat 64 82) := RegIs.of_saved hS₇ rfl (regIs_lit hm₆ rfl)
  have grbp₇ := regKeep hm₆ hS₇ rfl rfl grbp₅
  -- b67: the padding and the lanes XORed in, `keccak_f`
  have hwf₇ := r.frame_wf hpre hF₇.2.2.2 (fun _ ↦ 0) (r.pc b68Offset).toBitVec
  refine blk r hp b67_in_code (by native_decide) run_b67 hwf₇ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₇ ⟨known_ptr grbp₇, known_lit gbx₇, trivial⟩ trivial) fun st₈ hm₈ hpc₈ ↦ ?_
  have hAC₈ : r.AtCall st₈.data := Run.AtCall.of_match r hpre hF₇ hm₈ hwf₇ rfl (by native_decide)
  have hk₈ : KeptBy r _ m₇ st₈.data := keptBy_of_match hpre hm₈ hwf₇
  have hK₈ : Keep1 r c z st₈.data := hK₇.of_kept hk₈ (by native_decide) hz
  have hX := InlineTh.xorFinal hm₈ hwf₇ (r := 0) (b := r.base) (sz := frameRegion) rfl (oA := 768)
    (oK := 9144) (L := 82) (by native_decide) (by native_decide) hTl (by native_decide) hblk
  have hz200₇ : bytesOf m₇.dmem (r.base + BitVec.ofNat 64 768) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hcp₇
    rwa [List.length_replicate] at this
  have hXl : (xorBlock (List.replicate 200 0) (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))).length = 200 :=
    length_stateBytes _
  have hX' : BytesAt st₈.data.dmem (r.off 768) (xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))) := by
    have e : bytesOf (Env.ofMachine m₇ r.frameRegs (fun _ ↦ 0) (r.pc b68Offset).toBitVec).mem0
        (r.base + BitVec.ofNat 64 768) 200 = List.replicate 200 0 := hz200₇
    rw [e] at hX
    exact hX
  have hbo' : bytesOf st₈.data.dmem (r.off 768) 200 = xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)) := by
    have := bytesOf_of_bytesAt hX'
    rwa [hXl] at this
  refine keccakF_then hpre hc (Keep1.callClosed c z hz) hpc₈ hAC₈ hK₈ (a := 768) (regIs_ptr hm₈ rfl)
    (by native_decide) fun m₉ hF₉ hK₉ hS₉ hkc₉ hout ↦ ?_
  rw [hbo'] at hout
  exact cont _ ⟨hF₉, hK₉, hz, regKeep hm₈ hS₉ rfl rfl g12₇, regKeep hm₈ hS₉ rfl rfl g13₇,
    regKeep hm₈ hS₉ rfl rfl g15₇, regKeep hm₈ hS₉ rfl rfl g14₇, hout⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
