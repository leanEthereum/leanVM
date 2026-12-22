module

public import NativeRustcX64.SphincsVerify.Layers.Blocks
public import NativeRustcX64.SphincsVerify.Layers.Sig

/-!
# A layer's `wots_leaf` and the tag's test (x86-64)

`wots_stage`: a block of the frame that builds layer `l`'s key at `768` and calls `wots_leaf` on
the seed (`40`), the key, the message (`8344`), the counter (`6728 + 804 l`) and the chain values
(`5928 + 804 l`), then the tag byte's test. A layer without a codeword returns `0` (`Done false`),
else the output (the tag, 40 digits, the leaf) is at `9944` and the machine goes on at the layer's
`tree_fold` block. What the block must supply for the layer is its message, its key's bytes and the
registers it leaves.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **After a layer's `wots_leaf` and tag test**: a failure return, or the tree block `jt` with
the key at `768`, the leaf at `9985` and the registers `P`. -/
def WotsOut (r : Run) [Host] (l : Nat) (s : List UInt8) (jt : Nat) (P : MachineData → Prop)
    (st : MachineState) : Prop :=
  (wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = none ∧ r.Done false st) ∨
    ∃ x leaf, wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) = some (x, leaf) ∧
      st.pc = r.pc jt ∧ LI r st.data ∧ BytesAt st.data.dmem (r.off 768) (keyBytes (r.key l)) ∧
      BytesAt st.data.dmem (r.off 9985) leaf ∧ leaf.length = 20 ∧ P st.data

end

public section

/-- The failure label is the failure block. -/
theorem label47 (r : Run) [Host] (hp : Placed code r.k) :
    Kraken.Labels.label! ".LSphincsVerify_47" = r.pc b108Offset := hp.label label_47_at

variable (r : Run) [Host]

set_option linter.constructorNameAsVariable false in
/-- **A layer's `wots_leaf` and the tag's test.** -/
theorem wots_stage (hp : Placed code r.k) (hpre : r.Pre) (hlc : LayerCallees) {l : Nat} (hl : l < 3)
    {ds : List Directive} {jd jn jt : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {S' : SState}
    (hx : exec ds (fS k bd) = some (S', .call NativeRustcX64.Sphincs.WotsLeaf.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    (hkeep : liKeep S' = true) (hrdi : S'.reg .rdi = some (.ptr 0 9944))
    (hrsi : S'.reg .rsi = some (.ptr 0 40)) (hrdx : S'.reg .rdx = some (.ptr 0 768))
    (hrcx : S'.reg .rcx = some (.ptr 0 8344))
    (hr9 : S'.reg .r9 = some (.ptr 0 ((5928 + 804 * l : Nat) : Int)))
    (hr8 : S'.reg .r8 = some (.load 0 (6728 + 804 * l) 4))
    {dt : List Directive} {St : SState} (hbt : dt.IsInfixAt code jn) (hjt : jn + dt.length = jt)
    (hxt : exec dt (fS []) =
      some (St, .cond (SBool.cmp .eq .W8 (.load 0 9944 1) (.lit 1)).not ".LSphincsVerify_47"))
    (hkt : keepsRegs [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp] (fS []) St = true)
    (hmt : St.mem = []) {m : MachineData} (hLI : LI r m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    (hbd : AllOf (fun p ↦ (p.1.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)).toNat < p.2) bd)
    {s : List UInt8} (hs : s.length = 20) {P : MachineData → Prop}
    (hPk : ∀ m m' : MachineData,
      (∀ x ∈ [Reg64.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp], m'.regs.get64 x = m.regs.get64 x) →
        P m → P m')
    (hlay : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ →
      BytesAt m₁.dmem (r.off 8344) s ∧ BytesAt m₁.dmem (r.off 768) (keyBytes (r.key l)) ∧
        ∀ m₂, Saved m₁ m₂ → P m₂) :
    Eventually (step1 Host.exe) (WotsOut r l s jt P) ⟨m, r.pc jd⟩ := by
  obtain ⟨hF, hH⟩ := hLI
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc jn).toBitVec
  refine wots_block r hp hpre hlc hb hjn hx hfw hrsp hF hk hbd
    (o := 9944) (sd := 40) (kk := 768) (g := 8344) (sg := 5928 + 804 * l) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ hrdi, regIs_ptr0 r rfl hm₁ hrsi,
      regIs_ptr0 r rfl hm₁ hrdx, regIs_ptr0 r rfl hm₁ hrcx, regIs_ptr0 r rfl hm₁ hr9,
      fun m₂ hF₂ hS hc₁ hout hnone hsome ↦ ?_⟩
  have hH₁ : Held r m₁ := Held.of_block r hpre hH hm₁ hwf hkeep
  obtain ⟨hmsg, hkey, hPs⟩ := hlay m₁ hm₁
  obtain ⟨⟨hpk₁, hsig₁⟩, -⟩ := id hH₁
  have hseed : bytesOf m₁.dmem (r.off 40) 20 = r.seed := by
    rw [bytesOf_take hpk₁ 20 (by rw [r.hpk]; omega)]
    rfl
  have hmsgb : bytesOf m₁.dmem (r.off 8344) 20 = s := by
    rw [bytesOf_take hmsg 20 (by rw [hs]), List.take_of_length_le (by rw [hs])]
  have hkeyb : keyOfMem m₁.dmem (r.off 768) = r.key l :=
    keyOfMem_eq hkey (by show l < 256; omega)
  have hr8' : UInt32.ofNat (reg m₁ .r8).toNat = ctrOf r l := by
    have h1 : reg m₁ .r8 = (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec).load 0 (6728 + 804 * l) 4 :=
      hm₁.regs .r8 _ hr8
    have hc4 : BytesAt m.dmem (r.off (6728 + 804 * l)) (le32 (ctrOf r l)) := ctr_bytes r hH.1.2 hl
    rw [h1, Sym.Env.load_of_bytesAt (n := 4) (bs := le32 (ctrOf r l)) (length_le32 _)
      (by rw [Run.env_base0]; exact hc4)]
    exact ofNat_toNat_load4 _
  have hdig : digestsOfMem m₁.dmem (r.off (5928 + 804 * l)) 40 = chainsOf r l :=
    chain_digests r hsig₁ hl
  have hW : wotsLeaf (bytesOf m₁.dmem (r.off 40) 20) (keyOfMem m₁.dmem (r.off 768))
      (bytesOf m₁.dmem (r.off 8344) 20) (UInt32.ofNat (reg m₁ .r8).toNat)
      (digestsOfMem m₁.dmem (r.off (5928 + 804 * l)) 40) =
      wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) := by
    rw [hseed, hkeyb, hmsgb, hr8', hdig]
  have hH₂ : Held r m₂ :=
    Held.of_call r hpre hc₁ (a := 9944) (n := 61) (by omega) le_rfl hout (by omega) (by omega)
      (by omega) ⟨⟨hpk₁, hsig₁⟩, (hH₁.2 : r.Spills m₁)⟩
  have hkey₂ : BytesAt m₂.dmem (r.off 768) (keyBytes (r.key l)) :=
    r.bytesAt_of_call hpre hc₁ (a := 9944) (n := 61) (by omega) le_rfl hout
      (by rw [length_keyBytes]; omega) (by rw [length_keyBytes]; omega) hkey
  have hP₂ := hPs m₂ hS
  cases hres : wotsLeaf r.seed (r.key l) s (ctrOf r l) (chainsOf r l) with
  | none =>
    have hb := hnone (hW.trans hres)
    refine Eventually.bind (tag_block r hp hpre hbt hjt (label47 r hp) hxt hkt hmt hF₂ (t := 0)
      (rest := []) hb) fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    have hpc : pc = r.pc b108Offset := h2 (by decide)
    subst hpc
    exact Eventually.mono
      (fail_return r hp hpre m' (Frame_of_same r hF₂ hd (hreg .rsp (by simp))))
      fun st' hd' ↦ Or.inl ⟨hres, hd'⟩
  | some xl =>
    obtain ⟨x, leaf⟩ := xl
    have hb := hsome x leaf (hW.trans hres)
    have hlen := length_wotsLeaf hres
    have hleaf : BytesAt m₂.dmem (r.off 9985) leaf := by
      obtain ⟨-, h1⟩ := bytesAt_split (xs := [1]) (ys := x ++ leaf) hb
      obtain ⟨-, h2⟩ := bytesAt_split h1
      simp only [List.length_cons, List.length_nil] at h2
      rw [Sym.addr_add, hlen.1, Run.off_add] at h2
      exact h2
    refine Eventually.bind (tag_block r hp hpre hbt hjt (label47 r hp) hxt hkt hmt hF₂ (t := 1)
      (rest := x ++ leaf) hb) fun ⟨m', pc⟩ ⟨hd, hreg, h1, h2⟩ ↦ ?_
    exact .done _ (Or.inr ⟨x, leaf, hres, h1 rfl,
      ⟨Frame_of_same r hF₂ hd (hreg .rsp (by simp)), Held.of_dmem r hd hH₂⟩, hd ▸ hkey₂, hd ▸ hleaf, hlen.2,
      hPk m₂ m' hreg hP₂⟩)

end

end NativeRustcX64.SphincsVerifyProof.Layers
