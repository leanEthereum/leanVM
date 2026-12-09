module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlB

/-!
# A level's inlined `finalize` (x86-64)

From `N2` at `b74` (the buffer `T = seed | address | children`, the state zero): the state copied
to `680` (`memcpy`), the final block built at `1976` (`memset` of 136 bytes, `memcpy` of the 76
bytes of `T`, the padding XORed in, `b78`), its 17 lanes XORed into the copy and `keccak_f`: the
first 18 bytes of the permuted state are the level's `th` (**`node_hash`**, `N3` at `b79`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b79`**: the permuted state at `680`, the registers. -/
structure N3 [Labels] (r : Run) (c z : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep2 r c z m
  hz : z < 10
  r15 : Run.RegIs m .r15 (r.off 3272)
  r14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec
  rbx : Run.RegIs m .rbx (r.off 3472)
  out : BytesAt m.dmem (r.off 680) (keccakF (xorBlock (List.replicate 200 0)
    (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))))

end

public section

variable [Host] {r : Run}

/-- **The level's hash**: from `N2 r c z` at `b74`, `N3 r c z` at `b79`. -/
theorem node_hash (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : N2 r c z m) {R : MachineState → Prop}
    (cont : ∀ m', N3 r c z m' → Eventually (step1 Host.exe) R ⟨m', r.pc b79Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b74Offset⟩ := by
  obtain ⟨hF, hK, hz, h15, h14, h13, hst, hbuf⟩ := h
  have hc28 := hK.1.1.1.hc
  have hseed := length_seed r
  have hadn : (nodeAdrsOf r c z).length = 22 := length_forsNodeAdrs _ _ _ _
  have hchl := length_childrenOf r hc28 hz
  have hTl : (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z).length = 76 := by
    rw [List.length_append, List.length_append, hseed, hadn, hchl]
  -- b74: the state's copy
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc b75Offset).toBitVec
  refine blk r hp b74_in_code (by decide) run_b74 hwf (fun _ _ ↦ rfl)
    (match_frameS hpre hF ⟨known_ptr h15, known_label h14, trivial⟩ trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hAC₁ : r.AtCall st₁.data := Run.AtCall.of_match r hpre hF hm₁ hwf rfl (by decide +kernel)
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hK₁ : Keep2 r c z st₁.data := hK.of_kept hk₁ (by decide +kernel) hz
  have hst₁ := hk₁ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst
  have hbuf₁ := hk₁ (by rw [hTl]; omega) (by rw [hTl]; decide +kernel) hbuf
  have hz200 : bytesOf st₁.data.dmem (r.off 3272) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hst₁
    rwa [List.length_replicate] at this
  refine memcpy_then hpre hc (Keep2.callClosed c z hz) hpc₁ hAC₁ hK₁ (a := 680) (b := 3272) (n := 200)
    (regIs_ptr hm₁ rfl) (regIs_ptr hm₁ rfl) (toNat_of_lit hm₁ rfl (by decide)) (by decide) (by decide)
    (by decide) fun m₂ hF₂ hK₂ hS₂ hkc₂ hcp ↦ ?_
  rw [hz200] at hcp
  have hst₂ := hkc₂ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₁
  have hbuf₂ := hkc₂ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₁
  have g12 : Run.RegIs m₂ .r12 (r.off 680) := RegIs.of_saved hS₂ rfl (regIs_ptr hm₁ rfl)
  have g13 : Run.RegIs m₂ .r13 (BitVec.ofNat 64 76) := regKeep hm₁ hS₂ rfl rfl h13
  have g14 : Run.RegIs m₂ .r14 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₂ rfl (regIs_label hm₁ rfl)
  have g15 : Run.RegIs m₂ .r15 (r.off 3272) := RegIs.of_saved hS₂ rfl (regIs_ptr hm₁ rfl)
  -- b75
  have hwf₂ := r.frame_wf hpre hF₂.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b75_in_code (by decide) run_b75 hwf₂ (fun _ h ↦ nomatch h)
    (match_frameS hpre hF₂ ⟨known_lit g13, trivial⟩ trivial) fun st₃ hm₃ hpc₃ ↦ ?_
  refine pc_at (pc_false hpc₃) ?_
  have hF₃ : r.Frame st₃.data := Run.Frame.of_match r hpre hF₂ hm₃ hwf₂ rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (keepOK2_keepOK1 (by decide +kernel)))))
  have hk₃ : KeptBy r _ m₂ st₃.data := keptBy_of_match hpre hm₃ hwf₂
  have hK₃ : Keep2 r c z st₃.data := hK₂.of_kept hk₃ (by decide +kernel) hz
  have hst₃ := hk₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₂
  have hbuf₃ := hk₃ (by rw [hTl]; omega) (by rw [hTl]; decide +kernel) hbuf₂
  have hcp₃ := hk₃ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hcp
  have g12₃ := regIs_reg hm₃ rfl g12
  have g13₃ : Run.RegIs st₃.data .r13 (BitVec.ofNat 64 76) := regIs_lit hm₃ rfl
  have g14₃ := regIs_reg hm₃ rfl g14
  have g15₃ := regIs_reg hm₃ rfl g15
  -- b76: the final block's zeros
  have hwf₃ := r.frame_wf hpre hF₃.2.2.2 (fun _ ↦ 0) (r.pc b77Offset).toBitVec
  refine blk r hp b76_in_code (by decide) run_b76 hwf₃ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₃ (k := []) trivial trivial) fun st₄ hm₄ hpc₄ ↦ ?_
  have hAC₄ : r.AtCall st₄.data := Run.AtCall.of_match r hpre hF₃ hm₄ hwf₃ rfl (by decide +kernel)
  have hk₄ : KeptBy r _ st₃.data st₄.data := keptBy_of_match hpre hm₄ hwf₃
  have hK₄ : Keep2 r c z st₄.data := hK₃.of_kept hk₄ (by decide +kernel) hz
  have hst₄ := hk₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₃
  have hbuf₄ := hk₄ (by rw [hTl]; omega) (by rw [hTl]; decide +kernel) hbuf₃
  have hcp₄ := hk₄ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hcp₃
  refine memset_then hpre hc (Keep2.callClosed c z hz) hpc₄ hAC₄ hK₄ (a := 1976) (n := 136)
    (regIs_ptr hm₄ rfl) (toNat_of_lit hm₄ rfl (by decide)) (toNat_of_lit hm₄ rfl (by decide))
    (by decide) fun m₅ hF₅ hK₅ hS₅ hkc₅ hzr ↦ ?_
  have hst₅ := hkc₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hst₄
  have hbuf₅ := hkc₅ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₄
  have hcp₅ := hkc₅ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hcp₄
  have g12₅ := regKeep hm₄ hS₅ rfl rfl g12₃
  have g13₅ := regKeep hm₄ hS₅ rfl rfl g13₃
  have g14₅ := regKeep hm₄ hS₅ rfl rfl g14₃
  have g15₅ := regKeep hm₄ hS₅ rfl rfl g15₃
  have grbx₅ : Run.RegIs m₅ .rbx (r.off 1976) := RegIs.of_saved hS₅ rfl (regIs_ptr hm₄ rfl)
  -- b77: the buffer's bytes into the final block
  have hwf₅ := r.frame_wf hpre hF₅.2.2.2 (fun _ ↦ 0) (r.pc b78Offset).toBitVec
  refine blk r hp b77_in_code (by decide) run_b77 hwf₅ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₅ ⟨known_ptr grbx₅, known_lit g13₅, known_label g14₅, trivial⟩ trivial)
    fun st₆ hm₆ hpc₆ ↦ ?_
  have hAC₆ : r.AtCall st₆.data := Run.AtCall.of_match r hpre hF₅ hm₆ hwf₅ rfl (by decide +kernel)
  have hk₆ : KeptBy r _ m₅ st₆.data := keptBy_of_match hpre hm₆ hwf₅
  have hK₆ : Keep2 r c z st₆.data := hK₅.of_kept hk₆ (by decide +kernel) hz
  have hz200' := fun (h : BytesAt m₅.dmem (r.off 680) (List.replicate 200 0)) ↦
    hk₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) h
  have hcp₆ := hz200' hcp₅
  have hbuf₆ := hk₆ (by rw [hTl]; omega) (by rw [hTl]; decide +kernel) hbuf₅
  have hzr₆ := hk₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hzr
  have hbo : bytesOf st₆.data.dmem (r.off 3472) 76 = r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z := by
    have := bytesOf_of_bytesAt hbuf₆
    rwa [hTl] at this
  refine memcpy_then hpre hc (Keep2.callClosed c z hz) hpc₆ hAC₆ hK₆ (a := 1976) (b := 3472) (n := 76)
    (regIs_ptr hm₆ rfl) (regIs_ptr hm₆ rfl) (toNat_of_lit hm₆ rfl (by decide)) (by decide) (by decide)
    (by decide) fun m₇ hF₇ hK₇ hS₇ hkc₇ hcpT ↦ ?_
  rw [hbo] at hcpT
  have hst₇ := hkc₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
    (hk₆ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; decide +kernel) hst₅)
  have hcp₇ := hkc₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) hcp₆
  have hbuf₇ := hkc₇ (by rw [hTl]; omega) (by rw [hTl]; omega) hbuf₆
  have hz60 : BytesAt m₇.dmem (r.off 2052) (List.replicate (136 - 76) 0) := by
    have := zeros_at hzr₆ 76 60 (by omega)
    rw [Run.off_add] at this
    exact hkc₇ (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega) this
  have hblk : BytesAt m₇.dmem (r.off 1976)
      ((r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z) ++ List.replicate (136 - 76) 0) :=
    BytesAt.cat hcpT hz60 (by rw [hTl])
  have g12₇ := regKeep hm₆ hS₇ rfl rfl g12₅
  have g13₇ : Run.RegIs m₇ .r13 (BitVec.ofNat 64 76) := RegIs.of_saved hS₇ rfl (regIs_lit hm₆ rfl)
  have g14₇ : Run.RegIs m₇ .r14 (Labels.label "memcpy").toBitVec := RegIs.of_saved hS₇ rfl (regIs_label hm₆ rfl)
  have g15₇ := regKeep hm₆ hS₇ rfl rfl g15₅
  have grbx₇ : Run.RegIs m₇ .rbx (r.off 3472) := RegIs.of_saved hS₇ rfl (regIs_ptr hm₆ rfl)
  -- b78: the padding and the lanes XORed in, `keccak_f`
  have hwf₇ := r.frame_wf hpre hF₇.2.2.2 (fun _ ↦ 0) (r.pc b79Offset).toBitVec
  refine blk r hp b78_in_code (by decide) run_b78 hwf₇ (fun _ _ ↦ rfl)
    (match_frameS hpre hF₇ ⟨known_lit g13₇, known_ptr g12₇, trivial⟩ trivial) fun st₈ hm₈ hpc₈ ↦ ?_
  have hAC₈ : r.AtCall st₈.data := Run.AtCall.of_match r hpre hF₇ hm₈ hwf₇ rfl (by decide +kernel)
  have hk₈ : KeptBy r _ m₇ st₈.data := keptBy_of_match hpre hm₈ hwf₇
  have hK₈ : Keep2 r c z st₈.data := hK₇.of_kept hk₈ (by decide +kernel) hz
  have hX := InlineTh.xorFinal hm₈ hwf₇ (r := 0) (b := r.base) (sz := frameRegion) rfl (oA := 680)
    (oK := 1976) (L := 76) (by decide) (by decide +kernel) hTl (by decide) hblk
  have hz200₇ : bytesOf m₇.dmem (r.base + BitVec.ofNat 64 680) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hcp₇
    rwa [List.length_replicate] at this
  have hXl : (xorBlock (List.replicate 200 0) (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))).length = 200 :=
    length_stateBytes _
  have hX' : BytesAt st₈.data.dmem (r.off 680) (xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))) := by
    have e : bytesOf (Env.ofMachine m₇ r.frameRegs (fun _ ↦ 0) (r.pc b79Offset).toBitVec).mem0
        (r.base + BitVec.ofNat 64 680) 200 = List.replicate 200 0 := hz200₇
    rw [e] at hX
    exact hX
  have hbo' : bytesOf st₈.data.dmem (r.off 680) 200 = xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)) := by
    have := bytesOf_of_bytesAt hX'
    rwa [hXl] at this
  refine keccakF_then hpre hc (Keep2.callClosed c z hz) hpc₈ hAC₈ hK₈ (a := 680) (regIs_ptr hm₈ rfl)
    (by decide) fun m₉ hF₉ hK₉ hS₉ hkc₉ hout ↦ ?_
  rw [hbo'] at hout
  exact cont _ ⟨hF₉, hK₉, hz, regKeep hm₈ hS₉ rfl rfl g15₇, regKeep hm₈ hS₉ rfl rfl
    (by exact (g14₇ : Run.RegIs m₇ .r14 _)), RegIs.of_saved hS₉ rfl (regIs_reg hm₈ rfl grbx₇), hout⟩

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
