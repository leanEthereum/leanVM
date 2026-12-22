module

public import NativeRustcArm.SphincsVerify.Sem

/-!
# A layer's two calls

`Run.wotsStep`: a block ending in the call to `wots_leaf` from a state where the layer's key, the
message and the counter are as the model has them; its continuation gets what the callee wrote
(`LeafOut`). `Run.foldStep`: the block copying the leaf and calling `tree_fold`, its continuation
gets the fold's output. `keyKept`: the key struct survives a block or a call that writes elsewhere.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

/-- `keyOfMem` reads only the struct's 24 bytes. -/
theorem keyOfMem_congr {d d' : DataMem} {p : BitVec 64} (h : bytesOf d p 24 = bytesOf d' p 24) :
    keyOfMem d p = keyOfMem d' p := by
  have hb : ∀ i n, i + n ≤ 24 → bytesOf d (p + BitVec.ofNat 64 i) n =
      bytesOf d' (p + BitVec.ofNat 64 i) n := by
    intro i n hin
    unfold bytesOf at *
    apply List.ext_getElem (by simp)
    intro t h1 h2
    have := congrArg (fun L ↦ L[i + t]?) h
    simp only [List.getElem?_map, List.getElem?_range, show i + t < 24 by simp at h1; omega,
      Option.map_some] at this
    simp only [List.getElem_map, List.getElem_range]
    have e : p + BitVec.ofNat 64 i + BitVec.ofNat 64 t = p + BitVec.ofNat 64 (i + t) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [e]
    exact Option.some.inj this
  have h0 : bytesOf d p 1 = bytesOf d' p 1 := by simpa using hb 0 1 (by omega)
  have h8 : bytesOf d (p + 8) 8 = bytesOf d' (p + 8) 8 := hb 8 8 (by omega)
  have h16 : bytesOf d (p + 16) 4 = bytesOf d' (p + 16) 4 := hb 16 4 (by omega)
  simp only [keyOfMem, h0, h8, h16]

namespace Run

variable [Kraken.Labels] (r : Run)

/-- **The key struct is kept** when its 24 bytes are. -/
theorem keyKept (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    (h : ∀ bs : List UInt8, bs.length = 24 → BytesAt m.dmem (r.off 15256) bs →
      BytesAt m'.dmem (r.off 15256) bs) :
    keyOfMem m'.dmem (r.off 15256) = keyOfMem m.dmem (r.off 15256) := by
  have hb := bytesAt_bytesOf (r.frame_mapped hpre hF (a := 15256) (n := 24) (by omega)).1
  have hl : (bytesOf m.dmem (r.off 15256) 24).length = 24 := by simp [bytesOf]
  have := bytesOf_eq (h _ hl hb) hl
  exact keyOfMem_congr this

end Run

/-- Known registers: the pairs `(register, value)`. -/
abbrev RegVals := List (XReg × Sym)

/-- The symbolic state keeps these callee-saved registers at these values. -/
@[expose] def SymRegs (S : SState) : RegVals → Prop
  | [] => True
  | (y, v) :: ks => S.reg y = some v ∧ calleeSaved y = true ∧ SymRegs S ks

instance decSymRegs (S : SState) : ∀ kn : RegVals, Decidable (SymRegs S kn)
  | [] => isTrue trivial
  | (y, v) :: ks =>
    haveI := decSymRegs S ks
    inferInstanceAs (Decidable (S.reg y = some v ∧ calleeSaved y = true ∧ SymRegs S ks))

/-- A symbolic value that the layers' states agree on: a frame address or the word of the index
at `24`. -/
@[expose] def Stable (v : Sym) : Prop := v = .load 0 24 8 ∨ ∃ o : Nat, v = .ptr 0 o

namespace Run

variable (r : Run) [Kraken.Labels]

/-- A stable value is the same in two states that keep the index's words. -/
theorem eval_stable {v : Sym} (hv : Stable v) {m m' : MachineData} (hK : Keep r m)
    (hK' : Keep r m') : v.eval (r.env m) = v.eval (r.env m') := by
  rcases hv with rfl | ⟨o, rfl⟩
  · show (r.env m).load 0 24 8 = (r.env m').load 0 24 8
    rw [r.load_word hK.2.2.2.1, r.load_word hK'.2.2.2.1]
  · rw [eval_ptr0 (r := r), eval_ptr0 (r := r)]

end Run

/-- **Registers the block keeps through a call** are known after it. -/
theorem knownOK_of_call {r : Run} [Kraken.Labels] {m m₁ m₂ : MachineData} {S' : SState}
    (hm : Match (r.env m) S' m₁) (hS : Saved m₁ m₂) (hK : Keep r m) (hK' : Keep r m₂) :
    ∀ {kn : RegVals}, (∀ p ∈ kn, Stable p.2) → SymRegs S' kn → KnownOK r m₂ kn
  | [], _, _ => trivial
  | (y, v) :: ks, hst, ⟨h1, h2, h3⟩ => by
    refine ⟨?_, knownOK_of_call hm hS hK hK' (fun p hp ↦ hst p (List.mem_cons_of_mem _ hp)) h3⟩
    show (m₂.regs.getXReg y).toBitVec = v.eval (r.env m₂)
    rw [hS.1 y h2, hm.regs y _ h1]
    exact r.eval_stable (hst (y, v) List.mem_cons_self) hK hK'

variable [NativeRustcArm.Host]

/-- **The call to `wots_leaf` of layer `l`**, from a block that has written the key and the
message and whose registers point at the output `7512`, the seed `72`, the key `15256`, the
message `16056` and the layer's chain values; X4 is the counter. -/
theorem Run.wotsStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} (hl : l < 3) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : RegVals} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.WotsLeaf.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (h0 : S'.reg .X0 = some (.ptr 0 7512)) (h1 : S'.reg .X1 = some (.ptr 0 72))
    (h2 : S'.reg .X2 = some (.ptr 0 15256)) (h3 : S'.reg .X3 = some (.ptr 0 16056))
    (h4 : S'.reg .X4 = some (.load 0 (4472 + 804 * l + 800) 4))
    (h5 : S'.reg .X5 = some (.ptr 0 (4472 + 804 * l))) {s : List UInt8} (hs : s.length = 20)
    (hkey : ∀ m₁, Match (r.env m) S' m₁ → keyOfMem m₁.dmem (r.off 15256) = r.key l)
    (hmsg : ∀ m₁, Match (r.env m) S' m₁ → KB r S' m m₁ → BytesAt m₁.dmem (r.off 16056) s)
    {R : MachineState → Prop} {kn : RegVals} (hkn : SymRegs S' kn)
    (hst : ∀ p ∈ kn, Stable p.2)
    (cont : ∀ m₂, Keep r m₂ → KnownOK r m₂ kn →
      LeafOut r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots m₂.dmem (r.off 7512) →
      keyOfMem m₂.dmem (r.off 15256) = r.key l → BytesAt m₂.dmem (r.off 16056) s →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine r.wotsLeafCall hp hpre hc hb hj hx hok hK hk (o := 7512) (p := 72) (kk := 15256)
    (xx := 16056) (s := 4472 + 804 * l) h0 h1 h2 h3 h5 (by unfold Scratch; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have hF₁ := hK₁.1
  refine ⟨r.seed, r.key l, s, (r.layerSig l).counter, (r.layerSig l).wots, r.seed_eq hK₁.2.1,
    hkey m₁ hm₁, bytesOf_eq (hmsg m₁ hm₁ hkb) hs, ?_, r.chains_eq hK₁.2.1 hl, ?_⟩
  · have := hm₁.regs .X4 _ h4
    have e : (m₁.regs.getXReg .X4).toBitVec = (r.env m).load 0 (4472 + 804 * l + 800) 4 := this
    have : m₁.regs.X4.toNat = ((r.env m).load 0 (4472 + 804 * l + 800) 4).toNat := by
      rw [← e]; rfl
    rw [this]
    exact r.counter_eq hK.2.1 hl
  · intro m₂ hK₂ hS hKC hLeaf
    refine cont m₂ hK₂ (knownOK_of_call hm₁ hS hK hK₂ hst hkn) hLeaf ?_ ?_
    · rw [r.keyKept hpre hF₁ (m' := m₂) (fun bs hl' hb' ↦ hKC 15256 bs (by omega) (by omega) hb')]
      exact hkey m₁ hm₁
    · exact hKC 16056 s (by omega) (by omega) (hmsg m₁ hm₁ hkb)

/-- **A copy of 20 bytes** by three loads and stores, the writes given by their bytes. -/
theorem Run.copy20 (r : Run) {m m₁ : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m₁) {o a : Nat} (ho : o + 20 ≤ 16960)
    (w1 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 a 8, i))
    (w2 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 (a + 8) 8, i))
    (w3 : ∀ i < 4, findWrite 0 (o + 16 + i) S.mem = some (.load 0 (a + 16) 4, i))
    {bs : List UInt8} (hl : bs.length = 20) (hs : BytesAt m.dmem (r.off a) bs) :
    BytesAt m₁.dmem (r.off o) bs := by
  have a1 := r.write_load hm (o := o) (a := a) (n := 8) (by omega) (by omega) w1
    (bs := bs.take 8) (bytesAt_take hs 8) (by simp; omega)
  have a2 := r.write_load hm (o := o + 8) (a := a + 8) (n := 8) (by omega) (by omega) w2
    (bs := (bs.drop 8).take 8) (by
      have := bytesAt_slice hs 8 8 (by omega)
      rwa [Run.off_add] at this) (by simp; omega)
  have a3 := r.write_load hm (o := o + 16) (a := a + 16) (n := 4) (by omega) (by omega) w3
    (bs := bs.drop 16) (by
      have := bytesAt_slice hs 16 4 (by omega)
      rw [Run.off_add] at this
      rwa [List.take_of_length_le (by simp; omega)] at this) (by simp; omega)
  have c1 := bytesAt_cat (r := r) (o := o) (n := 8) (p := bs.take 8)
    (q := (bs.drop 8).take 8) (by simp; omega) a1 a2
  have := bytesAt_cat (r := r) (o := o) (n := 16) (p := bs.take 8 ++ (bs.drop 8).take 8)
    (q := bs.drop 16) (by simp; omega) c1 a3
  rwa [show bs.take 8 ++ (bs.drop 8).take 8 ++ bs.drop 16 = bs by
    rw [show bs.drop 16 = (bs.drop 8).drop 8 by simp [List.drop_drop], List.append_assoc,
      List.take_append_drop, List.take_append_drop]] at this

/-- **The call to `tree_fold` of layer `l`**, from the block that copies the one-time leaf out of
`wots_leaf`'s output (at `7512`, the leaf from `7553`) to `13656` and sets the registers: the
output at `7512`, the seed, the key, the leaf at `13656`, the path nodes `sp .. sp + n` of layer
`l`. -/
theorem Run.foldStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : RegVals} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.TreeFold.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {sp n : Nat} (h0 : S'.reg .X0 = some (.ptr 0 7512)) (h1 : S'.reg .X1 = some (.ptr 0 72))
    (h2 : S'.reg .X2 = some (.ptr 0 15256)) (h3 : S'.reg .X3 = some (.ptr 0 13656))
    (h4 : S'.reg .X4 = some (.ptr 0 (112 + 20 * sp))) (h5 : S'.reg .X5 = some (.lit n))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 20) (hsp : sp + n ≤ 30)
    (hpath : (r.sig.paths.drop sp).take n = r.sig.path l)
    (hmem : S'.mem = [⟨0, 13672, 4, .load 0 7569 4⟩, ⟨0, 13664, 8, .load 0 7561 8⟩,
      ⟨0, 13656, 8, .load 0 7553 8⟩]) (hnw : Run.noWriteIn S' 15256 24 = true)
    {s xs leaf : List UInt8}
    (hLeaf : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots = some (xs, leaf))
    (hout : BytesAt m.dmem (r.off 7512) (1 :: (xs ++ leaf)))
    (hkey : keyOfMem m.dmem (r.off 15256) = r.key l) {kn : RegVals}
    (hkn : SymRegs S' kn) (hst : ∀ p ∈ kn, Stable p.2) {R : MachineState → Prop}
    (cont : ∀ m₂, Keep r m₂ → KnownOK r m₂ kn →
      BytesAt m₂.dmem (r.off 7512) (treeFold r.seed (r.key l) leaf (r.sig.path l)) →
      keyOfMem m₂.dmem (r.off 15256) = r.key l →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  obtain ⟨hxl, hleafl⟩ := wotsLeaf_lengths hLeaf
  refine r.treeFoldCall hp hpre hc hb hj hx hok hK hk (o := 7512) (s := 72) (kk := 15256)
    (l := 13656) (p := 112 + 20 * sp) (n := n) h0 h1 h2 h3 h4 h5 hn1 hn2
    (by unfold Scratch; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have hleaf : BytesAt m₁.dmem (r.off 13656) leaf := by
    have h37 := bytesAt_slice hout 41 20 (by simp [hxl, hleafl])
    rw [Run.off_add] at h37
    have hd : ((1 :: (xs ++ leaf)).drop 41).take 20 = leaf := by
      rw [show (1 :: (xs ++ leaf)).drop 41 = leaf by
        rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
        simp [hxl]]
      exact List.take_of_length_le (by omega)
    rw [hd] at h37
    exact r.copy20 hm₁ (o := 13656) (a := 7553) (by omega)
      (fun i hi ↦ by rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp)
      (fun i hi ↦ by rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp)
      (fun i hi ↦ by rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp)
      hleafl (by simpa using h37)
  have hkey₁ : keyOfMem m₁.dmem (r.off 15256) = r.key l := by
    rw [r.keyKept hpre hK.1 (m' := m₁) (fun bs hl hb' ↦ hkb 15256 bs (by omega) (by rw [hl]; exact hnw) hb'),
      hkey]
  refine ⟨r.seed, r.key l, leaf, r.sig.path l, r.seed_eq hK₁.2.1, hkey₁, bytesOf_eq hleaf hleafl, ?_,
    fun m₂ hK₂ hS hKC hFold ↦ ?_⟩
  · rw [r.digests_paths hK₁.2.1 hsp, hpath]
  · refine cont m₂ hK₂ (knownOK_of_call hm₁ hS hK hK₂ hst hkn) hFold ?_
    rw [r.keyKept hpre hK₁.1 (m' := m₂) (fun bs hl hb' ↦ hKC 15256 bs (by omega) (by omega) hb')]
    exact hkey₁

end

end NativeRustcArm.SphincsVerifyProof
