module

public import NativeRustcX64.SphincsVerify.Layers.Tree0
public import NativeRustcX64.SphincsVerify.Layers.Num

/-!
# Layers 1 and 2's `wots_leaf` (`b89`, `b92`, x86-64)

Each copies the previous layer's root (`3272`) to `72`, builds the layer's key at `680` and calls
`wots_leaf` on the seed, the key, the message, the counter and the chain values; the tag byte is
tested (`b90`, `b93`). A layer without a codeword returns `0` (`Done false`), else the output is
at `3272` and the machine goes on to the layer's `tree_fold`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The tag test's result for layer `l` from `b89` or `b92`: a failure return, or the layer's
`tree_fold` block `jt` with the output at `3272`. -/
def WotsOutG (r : Run) [Host] (w : UInt64) (l : Nat) (s : List UInt8) (jt : Nat) (st : MachineState) :
    Prop :=
  (wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = none ∧ r.Done false st) ∨
    ∃ x leaf, wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = some (x, leaf) ∧
      st.pc = r.pc jt ∧ r.Frame st.data ∧
      Facts r st.data.dmem (LB r w ++ KF r l ++ [(3272, 91, 1 :: (x ++ leaf))]) ∧
      Run.RegIs st.data .rbx (r.off 16) ∧ Run.RegIs st.data .r14 (r.off 680) ∧
      Run.RegIs st.data .r15 (r.off 3345) ∧ Run.RegIs st.data .r12 (r.idx >>> 8).toBitVec

end

public section

variable (r : Run) [Host]

/-- **Layer 1's `wots_leaf`** from `b89`, and the tag's test. -/
theorem wots1 (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees) {m : MachineData}
    {w : UInt64} {s : List UInt8}
    (hF : r.Frame m) (hL : Facts r m.dmem (LB r w ++ [(3272, 18, s)]))
    (hbx : Run.RegIs m .rbx (r.off 16)) (h14 : Run.RegIs m .r14 (r.off 680))
    (h15 : Run.RegIs m .r15 (r.off 3345)) (h12 : Run.RegIs m .r12 (r.idx >>> 8).toBitVec) :
    Eventually (step1 Host.exe) (WotsOutG r w 1 s b91Offset) ⟨m, r.pc b89Offset⟩ := by
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) :=
    hL.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have e144 : BytesAt m.dmem (r.off 144) (wordBytes ((r.idx >>> 8) <<< 8)) := hL.get (o := 144) (n := 8) (by simp [LB])
  have hs : BytesAt m.dmem (r.off 3272) s := hL.get (o := 3272) (n := 18) (by simp [LB])
  have hslen : s.length = 18 := (Facts.mem hL (o := 3272) (n := 18) (bs := s) (by simp [LB])).1
  refine wots_block r hp hpre hl b89_in_code (jn := b90Offset) rfl run_b89 (by decide) rfl hF
    ⟨hbx.trans (eval_base r rfl 16).symm, h14.trans (eval_base r rfl 680).symm, trivial⟩ trivial
    (o := 3272) (sd := 16) (kk := 680) (g := 72) (sg := 21352) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      fun m₂ hF₂ hS hc₁ hout hnone hsome ↦ ?_⟩
  have hL₁ : Facts r m₁.dmem (LB r w ++ [(3272, 18, s)]) := Facts.of_block r rfl hm₁ hL (by facts_decL)
  have hpk₁ : BytesAt m₁.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LB])
  have hsig₁ : BytesAt m₁.dmem (r.off 14508) (sigImage r.sig) :=
    hL₁.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp₁ := sigParts r.hsig (sb := r.sigB) hsig₁
  have hmsg₁ : BytesAt m₁.dmem (r.off 72) s :=
    copy hm₁ (r := 0) (o := 72) (r' := 0) (o' := 3272) (n := 18) rfl (by decide) (by decide) hslen
      (by rw [Run.env_base0]; exact hs)
  have hload : (r.env m (fun _ ↦ 0) (r.pc b90Offset).toBitVec).load 0 144 8 = ((r.idx >>> 8) <<< 8).toBitVec :=
    load_word_eq _ (by rw [Run.env_base0]; exact e144)
  have hkey : KeyAt m₁.dmem (r.off 680) (r.key 1) := by
    show KeyAt m₁.dmem (r.off 680) (OtsKey.ofIndex 1 r.idx)
    rw [key1_eq]
    refine keyAt_of r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 680) rfl (by decide) (c := 1) (by decide)
    · exact (by
        have := bytesAt_val hm₁ (r := 0) (o := 688) rfl (by decide)
          (v := .bin .shr .W32 (.load 0 144 8) (.lit 16)) (by decide)
        rw [show Sym.eval (r.env m (fun _ ↦ 0) (r.pc b90Offset).toBitVec)
          (.bin .shr .W32 (.load 0 144 8) (.lit 16)) = ((r.idx >>> 8) >>> 8).toBitVec from
          tree1_val r.idx (idx_lt r) _ hload] at this
        exact this)
    · exact bytesAt_low hm₁ (r := 0) (o := 696) (sz := 25792) (v := .un (.zext .W8) .W32 (.reg .r12))
        rfl (by decide) (by decide) (leaf1_low r.idx _ h12)
  have hseed : bytesOf m₁.dmem (r.off 16) 18 = r.seed := by
    rw [bytesOf_take hpk₁ 18 (by rw [r.hpk]; omega)]
    rfl
  have hmsgb : bytesOf m₁.dmem (r.off 72) 18 = s := by
    rw [bytesOf_take hmsg₁ 18 (by rw [hslen]), List.take_of_length_le (by rw [hslen])]
  have hkeyb : keyOfMem m₁.dmem (r.off 680) = r.key 1 :=
    keyOfMem_eq hkey (by show (OtsKey.ofIndex 1 r.idx).layer < 256; rw [key1_eq]; exact (by decide : (1 : Nat) < 256))
  have hr8 : UInt32.ofNat (reg m₁ .r8).toNat = ctrOf r 1 := by
    have h1 : reg m₁ .r8 = (r.env m (fun _ ↦ 0) (r.pc b90Offset).toBitVec).load 0 22648 4 := hm₁.regs .r8 _ rfl
    have hc4 : BytesAt m.dmem (r.off 22648) (leWord32 (ctrOf r 1)) := by
      have := hsp.ct1
      rw [Run.off_add] at this
      rw [show leWord32 (ctrOf r 1) = (slice r.sigB 7006 4).reverse from
        leWord32_be32Of _ (length_slice (by rw [r.hsig]; decide))]
      exact this
    rw [h1, Sym.Env.load_of_bytesAt (n := 4) (bs := leWord32 (ctrOf r 1)) (length_leWord32 _)
      (by rw [Run.env_base0]; exact hc4)]
    exact ofNat_toNat_load4 _
  have hdig : digestsOfMem m₁.dmem (r.off 21352) 72 = chainsOf r 1 := by
    have hc : BytesAt m₁.dmem (r.off 21352) (slice r.sigB 7010 1296) := by
      have := hsp₁.ch1
      rw [Run.off_add] at this
      exact this
    rw [digestsOfMem_eq (S := r.sigB) (b := 7010) (n := 72) (by rw [r.hsig]; decide) hc]
    rfl
  have hW : wotsLeaf (bytesOf m₁.dmem (r.off 16) 18) (keyOfMem m₁.dmem (r.off 680))
      (bytesOf m₁.dmem (r.off 72) 18) (UInt32.ofNat (reg m₁ .r8).toNat)
      (digestsOfMem m₁.dmem (r.off 21352) 72) =
      wotsLeaf r.seed (r.key 1) s (ctrOf r 1) (chainsOf r 1) := by
    rw [hseed, hkeyb, hmsgb, hr8, hdig]
  have hLB₁ : Facts r m₁.dmem (LB r w) := ((facts_append r _ _ _).1 hL₁).1
  have hLB₂ : Facts r m₂.dmem (LB r w) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout hLB₁ (by facts_decL)
  have hKF₂ : Facts r m₂.dmem (KF r 1) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout (keyAt_facts r hkey) (by facts_decL)
  have hbx₂ : Run.RegIs m₂ .rbx (r.off 16) :=
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)
  have h14₂ : Run.RegIs m₂ .r14 (r.off 680) :=
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)
  have h15₂ : Run.RegIs m₂ .r15 (r.off 3345) := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15)
  have h12₂ : Run.RegIs m₂ .r12 (r.idx >>> 8).toBitVec :=
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)
  cases hres : wotsLeaf r.seed (r.key 1) s (ctrOf r 1) (chainsOf r 1) with
  | none =>
    have hb := hnone (hW.trans hres)
    refine Eventually.bind (tag_block r hp hpre b90_in_code (jn := b91Offset) rfl
      (hp.label label_51_at) run_b90 (by decide) (by decide) hF₂ (t := 0) (rest := []) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    have hpc : pc = r.pc b116Offset := h2 (by decide)
    subst hpc
    exact Eventually.mono (fail_return r hp hpre m' (Frame_of_same r hF₂ hd (hreg .rsp (by simp))))
      fun st' hd' ↦ Or.inl ⟨hres, hd'⟩
  | some xl =>
    obtain ⟨x, leaf⟩ := xl
    have hb := hsome x leaf (hW.trans hres)
    have hlen := length_wotsLeaf hres
    refine Eventually.bind (tag_block r hp hpre b90_in_code (jn := b91Offset) rfl
      (hp.label label_51_at) run_b90 (by decide) (by decide) hF₂ (t := 1) (rest := x ++ leaf) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    refine .done _ (Or.inr ⟨x, leaf, hres, h1 rfl, Frame_of_same r hF₂ hd (hreg .rsp (by simp)), ?_,
      (hreg .rbx (by simp)).trans hbx₂, (hreg .r14 (by simp)).trans h14₂,
      (hreg .r15 (by simp)).trans h15₂, (hreg .r12 (by simp)).trans h12₂⟩)
    rw [hd, facts_append, facts_append]
    exact ⟨⟨hLB₂, hKF₂⟩, ⟨by simp [hlen.1, hlen.2], hb⟩, trivial⟩

/-- **Layer 2's `wots_leaf`** from `b92`, and the tag's test. -/
theorem wots2 (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees) {m : MachineData}
    {w : UInt64} {s : List UInt8}
    (hw : (w >>> (16 : UInt64)) &&& (1023 : UInt64) = (r.idx >>> (16 : UInt64)) &&& (1023 : UInt64))
    (hF : r.Frame m) (hL : Facts r m.dmem (LB r w ++ [(3272, 18, s)]))
    (hbx : Run.RegIs m .rbx (r.off 16)) (h14 : Run.RegIs m .r14 (r.off 680))
    (h15 : Run.RegIs m .r15 (r.off 3345)) (h12 : Run.RegIs m .r12 (r.idx >>> 8).toBitVec) :
    Eventually (step1 Host.exe) (WotsOutG r w 2 s b94Offset) ⟨m, r.pc b92Offset⟩ := by
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) :=
    hL.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have e136 : BytesAt m.dmem (r.off 136) (wordBytes w) := hL.get (o := 136) (n := 8) (by simp [LB])
  have hs : BytesAt m.dmem (r.off 3272) s := hL.get (o := 3272) (n := 18) (by simp [LB])
  have hslen : s.length = 18 := (Facts.mem hL (o := 3272) (n := 18) (bs := s) (by simp [LB])).1
  refine wots_block r hp hpre hl b92_in_code (jn := b93Offset) rfl run_b92 (by decide) rfl hF
    ⟨hbx.trans (eval_base r rfl 16).symm, h14.trans (eval_base r rfl 680).symm, trivial⟩ trivial
    (o := 3272) (sd := 16) (kk := 680) (g := 72) (sg := 22652) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      fun m₂ hF₂ hS hc₁ hout hnone hsome ↦ ?_⟩
  have hL₁ : Facts r m₁.dmem (LB r w ++ [(3272, 18, s)]) := Facts.of_block r rfl hm₁ hL (by facts_decL)
  have hpk₁ : BytesAt m₁.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LB])
  have hsig₁ : BytesAt m₁.dmem (r.off 14508) (sigImage r.sig) :=
    hL₁.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LB])
  have hsp₁ := sigParts r.hsig (sb := r.sigB) hsig₁
  have hmsg₁ : BytesAt m₁.dmem (r.off 72) s :=
    copy hm₁ (r := 0) (o := 72) (r' := 0) (o' := 3272) (n := 18) rfl (by decide) (by decide) hslen
      (by rw [Run.env_base0]; exact hs)
  have hload : (r.env m (fun _ ↦ 0) (r.pc b93Offset).toBitVec).load 0 136 8 = w.toBitVec :=
    load_word_eq _ (by rw [Run.env_base0]; exact e136)
  have hkey : KeyAt m₁.dmem (r.off 680) (r.key 2) := by
    show KeyAt m₁.dmem (r.off 680) (OtsKey.ofIndex 2 r.idx)
    rw [key2_eq]
    refine keyAt_of r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 680) rfl (by decide) (c := 2) (by decide)
    · exact (by
        have := bytesAt_lit hm₁ (r := 0) (o := 688) rfl (by decide) (c := 0) (by decide)
        rw [show (r.idx >>> 16) >>> 10 = 0 from tree2_zero r.idx (idx_lt r)]
        exact this)
    · exact bytesAt_low hm₁ (r := 0) (o := 696) (sz := 25792)
        (v := .bin .and .W32 (.bin .shr .W32 (.load 0 136 8) (.lit 16)) (.lit 1023))
        rfl (by decide) (by decide) (leaf2_low r.idx w hw _ hload.symm.symm)
  have hseed : bytesOf m₁.dmem (r.off 16) 18 = r.seed := by
    rw [bytesOf_take hpk₁ 18 (by rw [r.hpk]; omega)]
    rfl
  have hmsgb : bytesOf m₁.dmem (r.off 72) 18 = s := by
    rw [bytesOf_take hmsg₁ 18 (by rw [hslen]), List.take_of_length_le (by rw [hslen])]
  have hkeyb : keyOfMem m₁.dmem (r.off 680) = r.key 2 :=
    keyOfMem_eq hkey (by show (OtsKey.ofIndex 2 r.idx).layer < 256; rw [key2_eq]; exact (by decide : (2 : Nat) < 256))
  have hr8 : UInt32.ofNat (reg m₁ .r8).toNat = ctrOf r 2 := by
    have h1 : reg m₁ .r8 = (r.env m (fun _ ↦ 0) (r.pc b93Offset).toBitVec).load 0 23948 4 := hm₁.regs .r8 _ rfl
    have hc4 : BytesAt m.dmem (r.off 23948) (leWord32 (ctrOf r 2)) := by
      have := hsp.ct2
      rw [Run.off_add] at this
      rw [show leWord32 (ctrOf r 2) = (slice r.sigB 8450 4).reverse from
        leWord32_be32Of _ (length_slice (by rw [r.hsig]; decide))]
      exact this
    rw [h1, Sym.Env.load_of_bytesAt (n := 4) (bs := leWord32 (ctrOf r 2)) (length_leWord32 _)
      (by rw [Run.env_base0]; exact hc4)]
    exact ofNat_toNat_load4 _
  have hdig : digestsOfMem m₁.dmem (r.off 22652) 72 = chainsOf r 2 := by
    have hc : BytesAt m₁.dmem (r.off 22652) (slice r.sigB 8454 1296) := by
      have := hsp₁.ch2
      rw [Run.off_add] at this
      exact this
    rw [digestsOfMem_eq (S := r.sigB) (b := 8454) (n := 72) (by rw [r.hsig]; decide) hc]
    rfl
  have hW : wotsLeaf (bytesOf m₁.dmem (r.off 16) 18) (keyOfMem m₁.dmem (r.off 680))
      (bytesOf m₁.dmem (r.off 72) 18) (UInt32.ofNat (reg m₁ .r8).toNat)
      (digestsOfMem m₁.dmem (r.off 22652) 72) =
      wotsLeaf r.seed (r.key 2) s (ctrOf r 2) (chainsOf r 2) := by
    rw [hseed, hkeyb, hmsgb, hr8, hdig]
  have hLB₁ : Facts r m₁.dmem (LB r w) := ((facts_append r _ _ _).1 hL₁).1
  have hLB₂ : Facts r m₂.dmem (LB r w) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout hLB₁ (by facts_decL)
  have hKF₂ : Facts r m₂.dmem (KF r 2) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout (keyAt_facts r hkey) (by facts_decL)
  have hbx₂ : Run.RegIs m₂ .rbx (r.off 16) :=
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)
  have h14₂ : Run.RegIs m₂ .r14 (r.off 680) :=
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl)
  have h15₂ : Run.RegIs m₂ .r15 (r.off 3345) := regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15)
  have h12₂ : Run.RegIs m₂ .r12 (r.idx >>> 8).toBitVec :=
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12)
  cases hres : wotsLeaf r.seed (r.key 2) s (ctrOf r 2) (chainsOf r 2) with
  | none =>
    have hb := hnone (hW.trans hres)
    refine Eventually.bind (tag_block r hp hpre b93_in_code (jn := b94Offset) rfl
      (hp.label label_51_at) run_b93 (by decide) (by decide) hF₂ (t := 0) (rest := []) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    have hpc : pc = r.pc b116Offset := h2 (by decide)
    subst hpc
    exact Eventually.mono (fail_return r hp hpre m' (Frame_of_same r hF₂ hd (hreg .rsp (by simp))))
      fun st' hd' ↦ Or.inl ⟨hres, hd'⟩
  | some xl =>
    obtain ⟨x, leaf⟩ := xl
    have hb := hsome x leaf (hW.trans hres)
    have hlen := length_wotsLeaf hres
    refine Eventually.bind (tag_block r hp hpre b93_in_code (jn := b94Offset) rfl
      (hp.label label_51_at) run_b93 (by decide) (by decide) hF₂ (t := 1) (rest := x ++ leaf) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    refine .done _ (Or.inr ⟨x, leaf, hres, h1 rfl, Frame_of_same r hF₂ hd (hreg .rsp (by simp)), ?_,
      (hreg .rbx (by simp)).trans hbx₂, (hreg .r14 (by simp)).trans h14₂,
      (hreg .r15 (by simp)).trans h15₂, (hreg .r12 (by simp)).trans h12₂⟩)
    rw [hd, facts_append, facts_append]
    exact ⟨⟨hLB₂, hKF₂⟩, ⟨by simp [hlen.1, hlen.2], hb⟩, trivial⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
