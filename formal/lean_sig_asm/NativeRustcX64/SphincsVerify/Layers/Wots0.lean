module

public import NativeRustcX64.SphincsVerify.Layers.Model
public import NativeRustcX64.SphincsVerify.Epilogue
public import NativeRustcX64.SphincsVerify.Parse.LayerGlue
public import NativeRustcX64.SphincsVerify.Parse.Layer0

/-!
# Layer 0's `wots_leaf` (`b86`, `b87`, x86-64)

`b86` builds layer 0's key at `680` (layer `0`, tree `[160]`, leaf `[152]`) and calls `wots_leaf`
on the seed (`16`), the key, the message (`72`), the counter (`21348`) and the chain values
(`20052`); `b87` tests the tag byte. A layer without a codeword returns `0` (`Done false`), else
the output is at `3272`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The layer's counter. -/
def ctrOf (r : Run) (l : Nat) : UInt32 := (r.sig.layers.getD l ⟨0, []⟩).counter

/-- The layer's chain values. -/
def chainsOf (r : Run) (l : Nat) : List (List UInt8) := (r.sig.layers.getD l ⟨0, []⟩).wots

/-- What the layers keep: the key, the parsed signature, the index's words, the message. -/
def LB (r : Run) (w : UInt64) : List (Nat × Nat × List UInt8) :=
  [(16, 36, r.pkB), (14508, 9930, sigImage r.sig), (160, 8, wordBytes (r.idx >>> 8)),
    (152, 8, wordBytes (r.idx &&& 255)), (144, 8, wordBytes ((r.idx >>> 8) <<< 8)),
    (136, 8, wordBytes w)]

/-- The base facts and the message at `72`. -/
def LF (r : Run) (w : UInt64) (s : List UInt8) : List (Nat × Nat × List UInt8) :=
  LB r w ++ [(72, 18, s)]

/-- Layer `l`'s key struct at `680`. -/
def KF (r : Run) (l : Nat) : List (Nat × Nat × List UInt8) :=
  [(680, 8, wordBytes (r.key l).layer.toUInt64), (688, 8, wordBytes (r.key l).tree),
    (696, 4, leWord32 (r.key l).leaf)]

/-- The tag test's result for layer `0`: a failure return, or `b88` with the output. -/
def Wots0Out (r : Run) [Host] (w : UInt64) (st : MachineState) : Prop :=
  (wotsLeaf r.seed (r.key 0) r.forsPk (ctrOf r 0) (chainsOf r 0) = none ∧ r.Done false st) ∨
    ∃ x leaf, wotsLeaf r.seed (r.key 0) r.forsPk (ctrOf r 0) (chainsOf r 0) = some (x, leaf) ∧
      st.pc = r.pc b88Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (LF r w r.forsPk ++ KF r 0 ++ [(3272, 91, 1 :: (x ++ leaf))]) ∧
      Run.RegIs st.data .rbx (r.off 16) ∧ Run.RegIs st.data .r12 (r.idx >>> 8).toBitVec

theorem keyAt_of (r : Run) {d : DataMem} {o : Nat} {k : OtsKey}
    (h0 : BytesAt d (r.off o) (wordBytes k.layer.toUInt64))
    (h1 : BytesAt d (r.off (o + 8)) (wordBytes k.tree))
    (h2 : BytesAt d (r.off (o + 16)) (leWord32 k.leaf)) : KeyAt d (r.off o) k := by
  unfold KeyAt
  exact ⟨h0, by rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Run.off_add]; exact h1,
    by rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Run.off_add]; exact h2⟩

theorem keyAt_facts (r : Run) [Labels] {d : DataMem} {l : Nat} (h : KeyAt d (r.off 680) (r.key l)) :
    Facts r d (KF r l) := by
  obtain ⟨k0, k1, k2⟩ := h
  rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Run.off_add] at k1
  rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Run.off_add] at k2
  exact ⟨⟨length_wordBytes _, k0⟩, ⟨length_wordBytes _, k1⟩, ⟨length_leWord32 _, k2⟩, trivial⟩

theorem facts_keyAt (r : Run) [Labels] {d : DataMem} {l : Nat} (h : Facts r d (KF r l)) :
    KeyAt d (r.off 680) (r.key l) :=
  keyAt_of r (o := 680) h.1.2 h.2.1.2 h.2.2.1.2

theorem Frame_of_same (r : Run) [Labels] {m m' : MachineData} (hF : r.Frame m)
    (hd : m'.dmem = m.dmem) (hsp : m'.regs.get64 .rsp = m.regs.get64 .rsp) : r.Frame m' :=
  ⟨hsp.trans hF.1, hd ▸ hF.2.1, hd ▸ hF.2.2.1, hd ▸ hF.2.2.2⟩

/-- The low bytes of a truncated loaded word. -/
theorem low4_trunc_load [Labels] (env : Env) {r o : Nat} {w : UInt64} (h : env.load r o 8 = w.toBitVec) :
    Low4 ((Sym.un .trunc .W32 (.load r o 8)).eval env) (leWord32 w.toUInt32) := by
  refine low4_of_toNat _ _ ?_
  show w.toUInt32.toNat = (UnOp.apply .trunc .W32 (env.load r o 8)).toNat % 2 ^ 32
  rw [h, trunc32_toNat, UInt64.toNat_toUInt32]
  simp [UInt64.toNat_toBitVec]

/-- A counter loaded from its bytes. -/
theorem ofNat_toNat_load4 (c : UInt32) :
    UInt32.ofNat (BitVec.ofInt 64 (Int.ofBytes (leWord32 c))).toNat = c := by
  rw [ofBytes_eq_leNat]
  have h := ofNat_leNat_leWord32 c
  apply UInt32.toNat_inj.mp
  have h' := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat', BitVec.toNat_ofNat] at h' ⊢
  omega

theorem leWord32_be32Of (b : List UInt8) (hb : b.length = 4) : leWord32 (be32Of b) = b.reverse :=
  le32_be32Of b hb

/-- Decides the layers' facts' checks. -/
macro "facts_decL" : tactic => `(tactic| (
  simp only [LF, LB, KF, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **Layer 0's `wots_leaf`** from `b86`, and the tag's test. -/
theorem wots0 (hp : Placed code r.k) (hpre : r.Pre) (hl : LayerCallees) {m : MachineData} {w : UInt64}
    (hF : r.Frame m) (hL : Facts r m.dmem (LF r w r.forsPk)) (hbx : Run.RegIs m .rbx (r.off 16))
    (h15 : Run.RegIs m .r15 (r.off 72)) :
    Eventually (step1 Host.exe) (Wots0Out r w) ⟨m, r.pc b86Offset⟩ := by
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) :=
    hL.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LF, LB])
  have hsp := sigParts r.hsig (sb := r.sigB) hsig
  have e160 : BytesAt m.dmem (r.off 160) (wordBytes (r.idx >>> 8)) := hL.get (o := 160) (n := 8) (by simp [LF, LB])
  have e152 : BytesAt m.dmem (r.off 152) (wordBytes (r.idx &&& 255)) := hL.get (o := 152) (n := 8) (by simp [LF, LB])
  refine wots_block r hp hpre hl b86_in_code (jn := b87Offset) rfl run_b86 (by decide) rfl hF
    ⟨hbx.trans (eval_base r rfl 16).symm, h15.trans (eval_base r rfl 72).symm, trivial⟩ trivial
    (o := 3272) (sd := 16) (kk := 680) (g := 72) (sg := 20052) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl,
      fun m₂ hF₂ hS hc₁ hout hnone hsome ↦ ?_⟩
  have hL₁ : Facts r m₁.dmem (LF r w r.forsPk) := Facts.of_block r rfl hm₁ hL (by facts_decL)
  have hpk₁ : BytesAt m₁.dmem (r.off 16) r.pkB := hL₁.get (o := 16) (n := 36) (by simp [LF, LB])
  have hmsg₁ : BytesAt m₁.dmem (r.off 72) r.forsPk := hL₁.get (o := 72) (n := 18) (by simp [LF, LB])
  have hsig₁ : BytesAt m₁.dmem (r.off 14508) (sigImage r.sig) :=
    hL₁.get (o := 14508) (n := 9930) (bs := sigImage r.sig) (by simp [LF, LB])
  have hsp₁ := sigParts r.hsig (sb := r.sigB) hsig₁
  have hload160 : (r.env m (fun _ ↦ 0) (r.pc b87Offset).toBitVec).load 0 160 8 = (r.idx >>> 8).toBitVec :=
    load_word_eq _ (by rw [Run.env_base0]; exact e160)
  have hload152 : (r.env m (fun _ ↦ 0) (r.pc b87Offset).toBitVec).load 0 152 8 = (r.idx &&& 255).toBitVec :=
    load_word_eq _ (by rw [Run.env_base0]; exact e152)
  have hkey : KeyAt m₁.dmem (r.off 680) (r.key 0) := by
    show KeyAt m₁.dmem (r.off 680) (OtsKey.ofIndex 0 r.idx)
    rw [key0_eq]
    refine keyAt_of r ?_ ?_ ?_
    · exact bytesAt_lit hm₁ (r := 0) (o := 680) rfl (by decide) (c := 0) (by decide)
    · exact copy hm₁ (r := 0) (o := 688) (r' := 0) (o' := 160) (n := 8) rfl (by decide) (by decide)
        (length_wordBytes _) (by rw [Run.env_base0]; exact e160)
    · exact bytesAt_low hm₁ (r := 0) (o := 696) (sz := 25792) (v := .un .trunc .W32 (.load 0 152 8))
        rfl (by decide) (by decide) (low4_trunc_load _ hload152)
  have hseed : bytesOf m₁.dmem (r.off 16) 18 = r.seed := by
    rw [bytesOf_take hpk₁ 18 (by rw [r.hpk]; omega)]
    rfl
  have hmsgb : bytesOf m₁.dmem (r.off 72) 18 = r.forsPk := by
    rw [bytesOf_take hmsg₁ 18 (by rw [length_forsPk]), List.take_of_length_le (by rw [length_forsPk])]
  have hkeyb : keyOfMem m₁.dmem (r.off 680) = r.key 0 :=
    keyOfMem_eq hkey (by show (OtsKey.ofIndex 0 r.idx).layer < 256; rw [key0_eq]; exact (by decide : (0 : Nat) < 256))
  have hr8 : UInt32.ofNat (reg m₁ .r8).toNat = ctrOf r 0 := by
    have h1 : reg m₁ .r8 = (r.env m (fun _ ↦ 0) (r.pc b87Offset).toBitVec).load 0 21348 4 := hm₁.regs .r8 _ rfl
    have hc4 : BytesAt m.dmem (r.off 21348) (leWord32 (ctrOf r 0)) := by
      have := hsp.ct0
      rw [Run.off_add] at this
      rw [show leWord32 (ctrOf r 0) = (slice r.sigB 5562 4).reverse from
        leWord32_be32Of _ (length_slice (by rw [r.hsig]; decide))]
      exact this
    rw [h1, Sym.Env.load_of_bytesAt (n := 4) (bs := leWord32 (ctrOf r 0)) (length_leWord32 _)
      (by rw [Run.env_base0]; exact hc4)]
    exact ofNat_toNat_load4 _
  have hdig : digestsOfMem m₁.dmem (r.off 20052) 72 = chainsOf r 0 := by
    have hc : BytesAt m₁.dmem (r.off 20052) (slice r.sigB 5566 1296) := by
      have := hsp₁.ch0
      rw [Run.off_add] at this
      exact this
    rw [digestsOfMem_eq (S := r.sigB) (b := 5566) (n := 72) (by rw [r.hsig]; decide) hc]
    rfl
  have hW : wotsLeaf (bytesOf m₁.dmem (r.off 16) 18) (keyOfMem m₁.dmem (r.off 680))
      (bytesOf m₁.dmem (r.off 72) 18) (UInt32.ofNat (reg m₁ .r8).toNat)
      (digestsOfMem m₁.dmem (r.off 20052) 72) =
      wotsLeaf r.seed (r.key 0) r.forsPk (ctrOf r 0) (chainsOf r 0) := by
    rw [hseed, hkeyb, hmsgb, hr8, hdig]
  have hL₂ : Facts r m₂.dmem (LF r w r.forsPk) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout hL₁ (by facts_decL)
  have hKF₂ : Facts r m₂.dmem (KF r 0) :=
    Facts.of_call r hpre hc₁ (by decide) le_rfl hout (keyAt_facts r hkey) (by facts_decL)
  have hbx₂ : Run.RegIs m₂ .rbx (r.off 16) :=
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl)
  have h12₂ : Run.RegIs m₂ .r12 (r.idx >>> 8).toBitVec :=
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans hload160)
  cases hres : wotsLeaf r.seed (r.key 0) r.forsPk (ctrOf r 0) (chainsOf r 0) with
  | none =>
    have hb := hnone (hW.trans hres)
    refine Eventually.bind (tag_block r hp hpre b87_in_code (jn := b88Offset) rfl
      (hp.label label_51_at) run_b87 (by decide) (by decide) hF₂ (t := 0) (rest := []) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    have hpc : pc = r.pc b116Offset := h2 (by decide)
    subst hpc
    exact Eventually.mono (fail_return r hp hpre m' (Frame_of_same r hF₂ hd (hreg .rsp (by simp))))
      fun st' hd' ↦ Or.inl ⟨hres, hd'⟩
  | some xl =>
    obtain ⟨x, leaf⟩ := xl
    have hb := hsome x leaf (hW.trans hres)
    have hlen := length_wotsLeaf hres
    refine Eventually.bind (tag_block r hp hpre b87_in_code (jn := b88Offset) rfl
      (hp.label label_51_at) run_b87 (by decide) (by decide) hF₂ (t := 1) (rest := x ++ leaf) hb)
      fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    refine .done _ (Or.inr ⟨x, leaf, hres, h1 rfl, Frame_of_same r hF₂ hd (hreg .rsp (by simp)), ?_,
      (hreg .rbx (by simp)).trans hbx₂, (hreg .r12 (by simp)).trans h12₂⟩)
    rw [hd, facts_append, facts_append]
    exact ⟨⟨hL₂, hKF₂⟩, ⟨by simp [hlen.1, hlen.2], hb⟩, trivial⟩

end

end NativeRustcX64.SphincsVerifyProof.Layers
