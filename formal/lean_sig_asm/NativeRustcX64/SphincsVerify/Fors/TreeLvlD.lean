module

public import NativeRustcX64.SphincsVerify.Fors.TreeLvlC

/-!
# A level's end (x86-64)

From `N3` at `b66`: the first 18 bytes of the permuted state are the next value (`forsUpTo r c
(z + 1)`), copied to `5168`; the registers reloaded from the spills; the loop back to `b38` for
the next level (`AtNode r c (z + 1)`), or, after the tenth, `AtTail` at `b67` (**`node_end`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash
  Native.Keccak
open NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- **At `b67`**: tree `c`'s root at `5168`, the registers reloaded. -/
structure AtTail [Labels] (r : Run) (c : Nat) (m : MachineData) : Prop where
  frame : r.Frame m
  keep : Keep0 r c m
  regs : HR r m
  root : BytesAt m.dmem (r.off 5168) (r.forsRoot c)

end

public section

variable [Host] {r : Run}

/-- **A level's end**: from `N3 r c z` at `b66`, the next level at `b38`, or the tail at `b67`. -/
theorem node_end (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {c z : Nat} {m : MachineData} (h : N3 r c z m) {R : MachineState → Prop}
    (cont : ∀ m', AtNode r c (z + 1) m' → Eventually (step1 Host.exe) R ⟨m', r.pc b38Offset⟩)
    (cont' : z + 1 = 10 → ∀ m', AtTail r c m' → Eventually (step1 Host.exe) R ⟨m', r.pc b67Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b66Offset⟩ := by
  obtain ⟨hF, hK, hz, h12, h13, h14, h15, hout⟩ := h
  have hc16 := hK.1.1.hc
  have hlw := NativeRustc.length_wordBytes
  have hTl : (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z).length = 76 := by
    rw [List.length_append, List.length_append, length_seed, show (nodeAdrsOf r c z).length = 22 from length_forsNodeAdrs _ _ _ _, length_childrenOf r hc16 hz]
  have hnew : forsUpTo r c (z + 1) = (keccakF (xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)))).take 18 := by
    rw [forsUpTo_succ, forsStep_eq, th_short (by rw [hTl]; decide)]
  have hl18 := length_forsUpTo r c (z + 1)
  have hXl : (keccakF (xorBlock (List.replicate 200 0)
      (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z)))).length = 200 := length_stateBytes _
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  refine blk r hp b66_in_code (by decide) run_b66 hwf (fun _ h ↦ nomatch h)
    (match_frameS hpre hF (k := []) trivial trivial) fun st₁ hm₁ hpc₁ ↦ ?_
  have hF₁ : r.Frame st₁.data := Run.Frame.of_match r hpre hF hm₁ hwf rfl (frameWrites_of (keepOK0_keepOKB (keepOK1_keepOK0 (by decide +kernel))))
  have hl840 : (r.env m (fun _ ↦ 0) 0).load 0 840 8 = BitVec.ofNat 64 z := env_load_word rfl hK.2.w840
  have key : st₁.pc = if z + 1 = 10 then r.pc b67Offset else Labels.label ".LSphincsVerify_6" := by
    have := pc_cond hpc₁
    rw [this]
    show (if (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 ((r.env m (fun _ ↦ 0) 0).load 0 840 8)
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 10))) = true then Labels.label ".LSphincsVerify_6" else
        r.pc (b66Offset + b66.length)) = _
    rw [hl840]
    have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (z + 1) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
    have e2 : (BitVec.ofNat 64 (z + 1) == BitVec.ofNat 64 10) = decide (z + 1 = 10) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        exact this
      · intro h; rw [h]
    rw [e1]
    show (if (!(BitVec.ofNat 64 (z + 1) == BitVec.ofNat 64 10)) = true then _ else _) = _
    rw [e2]
    by_cases h : z + 1 = 10
    · simp only [h, decide_true, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rfl
    · simp [h]
  have hk₁ : KeptBy r _ m st₁.data := keptBy_of_match hpre hm₁ hwf
  have hK₁ : Keep0 r c st₁.data := hK.1.of_kept hk₁ (by decide +kernel)
  generalize hO : keccakF (xorBlock (List.replicate 200 0)
    (finalBlock (r.seed ++ nodeAdrsOf r c z ++ childrenOf r c z))) = O at hout hnew hXl
  have hcur : BytesAt st₁.data.dmem (r.off 5168) (forsUpTo r c (z + 1)) := by
    rw [hnew]
    refine copy18' hm₁ (b := r.base) (sz := 14400) (o := 5168) rfl (by decide)
      (v1 := .load 0 120 8) (v2 := .load 0 128 8) (v3 := .un .trunc .W16 (.load 0 136 8))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (X := O.take 18)
      (by simp [hXl]) ?_ ?_ ?_
    · have := bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 120) hout (d := 0) (n := 8)
        (by omega) (by omega)
      rw [List.take_take]
      simpa using this
    · have := bytes_frameLoad (env := r.env m (fun _ ↦ 0) 0) (o0 := 120) hout (d := 8) (n := 8)
        (by omega) (by omega)
      rw [List.drop_take, List.take_take]
      exact this
    · have := bytes_trunc16load (env := r.env m (fun _ ↦ 0)) (k := 0) (o := 136) (bs := (O.drop 16).take 8)
        (by have := BytesAt.slice hout 16 8; rw [Run.off_add] at this; exact this)
        (by simp [hXl])
      rw [List.drop_take, List.take_take] at *
      exact this
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (z + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  have hr9 : Run.RegIs st₁.data .r9 (BitVec.ofNat 64 (z + 1)) := by
    unfold Run.RegIs reg
    rw [hm₁.regs .r9 _ rfl]
    show BinOp.apply .add .W64 ((r.env m (fun _ ↦ 0) 0).load 0 840 8) (BitVec.ofNat 64 1) = _
    rw [hl840, e1]
  have hrbx : wordBytes (UInt64.ofBitVec (reg st₁.data .rbx)) = be64 (r.key 0).tree := by
    unfold reg
    rw [hm₁.regs .rbx _ rfl, ← bytes_word]
    exact bytes_load (env := r.env m (fun _ ↦ 0) 0) (k := 0) (o := 816) hK.1.1.w816 rfl (by decide)
  have hrbp : wordBytes (UInt64.ofBitVec (reg st₁.data .rbp)) = be32 (r.key 0).leaf ++ [0, 0, 0, 0] := by
    unfold reg
    rw [hm₁.regs .rbp _ rfl, ← bytes_word]
    exact bytes_load4 (env := r.env m (fun _ ↦ 0) 0) (k := 0) (o := 780) hK.1.1.w780 rfl
  have hR : HR r st₁.data := ⟨regIs_reg hm₁ rfl h12, regIs_reg hm₁ rfl h13, regIs_reg hm₁ rfl h14,
    regIs_reg hm₁ rfl h15, hrbx, hrbp⟩
  by_cases h : z + 1 = 10
  · simp only [h, ↓reduceIte] at key
    refine pc_at key (cont' h _ ⟨hF₁, hK₁, hR, ?_⟩)
    rw [forsRoot_eq r hc16, ← h]
    exact hcur
  · simp only [h, ↓reduceIte] at key
    rw [labelAt r hp b38_in_code rfl] at key
    exact pc_at key (cont _ ⟨hF₁, hK₁, by omega, hR, hr9, hcur⟩)

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
