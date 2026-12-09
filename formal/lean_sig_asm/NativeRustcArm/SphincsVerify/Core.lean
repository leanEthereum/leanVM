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

variable [Labels] (r : Run)

/-- **The key struct is kept** when its 24 bytes are. -/
theorem keyKept (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    (h : ∀ bs : List UInt8, bs.length = 24 → BytesAt m.dmem (r.off 22544) bs →
      BytesAt m'.dmem (r.off 22544) bs) :
    keyOfMem m'.dmem (r.off 22544) = keyOfMem m.dmem (r.off 22544) := by
  have hb := bytesAt_bytesOf (r.frame_mapped hpre hF (a := 22544) (n := 24) (by omega)).1
  have hl : (bytesOf m.dmem (r.off 22544) 24).length = 24 := by simp [bytesOf]
  have := bytesOf_eq (h _ hl hb) hl
  exact keyOfMem_congr this

end Run

/-- The frame pointers as known registers. -/
@[expose] def ptrList (kn : List (XReg × Nat)) : List (XReg × Sym) := kn.map fun p ↦ (p.1, .ptr 0 p.2)

/-- The symbolic state keeps these frame pointers in callee-saved registers. -/
@[expose] def PtrRegs (S : SState) : List (XReg × Nat) → Prop
  | [] => True
  | (y, o) :: ks => S.reg y = some (.ptr 0 o) ∧ calleeSaved y = true ∧ PtrRegs S ks

/-- **Frame pointers in callee-saved registers survive a block and a call.** -/
theorem knownOK_of_call {r : Run} [Labels] {m m₁ m₂ : MachineData} {S' : SState}
    (hm : Match (r.env m) S' m₁) (hS : Saved m₁ m₂) :
    ∀ {kn : List (XReg × Nat)}, PtrRegs S' kn → KnownOK r m₂ (ptrList kn)
  | [], _ => trivial
  | (y, o) :: ks, ⟨h1, h2, h3⟩ => by
    refine ⟨?_, knownOK_of_call hm hS h3⟩
    show (m₂.regs.getXReg y).toBitVec = (Sym.ptr 0 o).eval (r.env m₂)
    have := regIs_ptr hm h1
    rw [eval_ptr0]
    unfold Run.RegIs at this
    rw [hS.1 y h2]
    exact this

variable [NativeRustcArm.Host]

-- The linter's `whnf` unfolds `wotsLeaf` on the free variables of the hypotheses.
set_option linter.constructorNameAsVariable false in
/-- **The call to `wots_leaf` of layer `l`**, from a block that has written the key, the counter and
the message, and whose registers point at the output, the seed, the key, the message and the
layer's chain values. -/
theorem Run.wotsStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} (hl : l < 3) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.WotsLeaf.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    (h0 : S'.reg .X0 = some (.ptr 0 10520)) (h1 : S'.reg .X1 = some (.ptr 0 56))
    (h2 : S'.reg .X2 = some (.ptr 0 22544)) (h3 : S'.reg .X3 = some (.ptr 0 25640))
    (h4 : S'.reg .X4 = some (.load 0 (5636 + 1300 * l + 1296) 4))
    (h5 : S'.reg .X5 = some (.ptr 0 (5636 + 1300 * l))) {s : List UInt8} (hs : s.length = 18)
    (hkey : ∀ m₁, Match (r.env m) S' m₁ → keyOfMem m₁.dmem (r.off 22544) = r.key l)
    (hmsg : ∀ m₁, Match (r.env m) S' m₁ → KB r S' m m₁ → BytesAt m₁.dmem (r.off 25640) s)
    {R : MachineState → Prop}
    {kn : List (XReg × Nat)} (hkn : PtrRegs S' kn)
    (cont : ∀ m₂, Keep r m₂ → KnownOK r m₂ (ptrList kn) →
      LeafOut r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots m₂.dmem (r.off 10520) →
      keyOfMem m₂.dmem (r.off 22544) = r.key l → BytesAt m₂.dmem (r.off 25640) s →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  refine r.wotsLeafCall hp hpre hc hb hj hx hok hK hk (o := 10520) (p := 56) (kk := 22544)
    (xx := 25640) (s := 5636 + 1300 * l) h0 h1 h2 h3 h5 (by unfold Scratch; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fun m₁ hm₁ hK₁ hkb₁ ↦ ?_
  refine ⟨r.seed, r.key l, s, (r.layerSig l).counter, (r.layerSig l).wots, r.seed_eq hK₁.2.1,
    hkey m₁ hm₁, bytesOf_eq (hmsg m₁ hm₁ hkb₁) hs, ?_, r.chains_eq hK₁.2.1 hl, ?_⟩
  · have := hm₁.regs .X4 _ h4
    have e : (m₁.regs.getXReg .X4).toBitVec = (r.env m).load 0 (5636 + 1300 * l + 1296) 4 := this
    have : m₁.regs.X4.toNat = ((r.env m).load 0 (5636 + 1300 * l + 1296) 4).toNat := by
      rw [← e]; rfl
    rw [this]
    exact r.counter_eq hK.2.1 hl
  · intro m₂ hK₂ hS hKC hLeaf
    refine cont m₂ hK₂ (knownOK_of_call hm₁ hS hkn) hLeaf ?_ ?_
    · rw [r.keyKept hpre hK₁.1 (m' := m₂) (fun bs hl hb ↦ hKC 22544 bs (by omega) (by omega) hb)]
      exact hkey m₁ hm₁
    · exact hKC 25640 s (by omega) (by omega) (hmsg m₁ hm₁ hkb₁)

/-- **A copy of 18 bytes** by three loads and stores. -/
theorem Run.copy18 (r : Run) {m m₁ : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m₁) {o a : Nat} (ho : o + 18 ≤ 25776)
    (hmem : S.mem = [⟨0, o + 16, 2, .load 0 (a + 16) 2⟩, ⟨0, o + 8, 8, .load 0 (a + 8) 8⟩,
      ⟨0, o, 8, .load 0 a 8⟩]) {bs : List UInt8} (hl : bs.length = 18)
    (hs : BytesAt m.dmem (r.off a) bs) : BytesAt m₁.dmem (r.off o) bs := by
  have a1 := r.write_load hm (o := o) (a := a) (n := 8) (by omega) (by omega)
    (by intro i hi; rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp) (bs := bs.take 8) (bytesAt_take hs 8)
    (by simp; omega)
  have a2 := r.write_load hm (o := o + 8) (a := a + 8) (n := 8) (by omega) (by omega)
    (by intro i hi; rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp) (bs := (bs.drop 8).take 8) (by
      have := bytesAt_slice hs 8 8 (by omega)
      rwa [Run.off_add] at this) (by simp; omega)
  have a3 := r.write_load hm (o := o + 16) (a := a + 16) (n := 2) (by omega) (by omega)
    (by intro i hi; rw [hmem]; simp only [findWrite_cons]; split_ifs <;> simp only [true_and] at * <;> first | (exfalso; omega) | simp) (bs := bs.drop 16) (by
      have := bytesAt_slice hs 16 2 (by omega)
      rw [Run.off_add] at this
      rwa [List.take_of_length_le (by simp; omega)] at this) (by simp; omega)
  have c1 := bytesAt_cat (r := r) (o := o) (n := 8) (p := bs.take 8)
    (q := (bs.drop 8).take 8) (by simp; omega) a1 a2
  have := bytesAt_cat (r := r) (o := o) (n := 16) (p := bs.take 8 ++ (bs.drop 8).take 8)
    (q := bs.drop 16) (by simp; omega) c1 a3
  rwa [show bs.take 8 ++ (bs.drop 8).take 8 ++ bs.drop 16 = bs by
    rw [show bs.drop 16 = (bs.drop 8).drop 8 by simp [List.drop_drop], List.append_assoc,
      List.take_append_drop, List.take_append_drop]] at this

set_option linter.constructorNameAsVariable false in
/-- **The call to `tree_fold` of layer `l`**, from the block that copies the one-time leaf out of
`wots_leaf`'s output and sets the registers: the output at `10520`, the seed, the key, the leaf at
`21248`, the path nodes `sp .. sp + n` (layer `l`'s path). -/
theorem Run.foldStep (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : LayerCallees) {l : Nat} {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Sphincs.TreeFold.entryLabel))
    (hok : keepOK S' = true) {m : MachineData} (hK : Keep r m) (hk : KnownOK r m k)
    {sp n : Nat} (h0 : S'.reg .X0 = some (.ptr 0 10520)) (h1 : S'.reg .X1 = some (.ptr 0 56))
    (h2 : S'.reg .X2 = some (.ptr 0 22544)) (h3 : S'.reg .X3 = some (.ptr 0 21248))
    (h4 : S'.reg .X4 = some (.ptr 0 (9536 + 18 * sp))) (h5 : S'.reg .X5 = some (.lit n))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 10) (hsp : sp + n ≤ 26)
    (hpath : (r.sig.paths.drop sp).take n = r.sig.path l)
    (hmem : S'.mem = [⟨0, 21264, 2, .load 0 10609 2⟩, ⟨0, 21256, 8, .load 0 10601 8⟩,
      ⟨0, 21248, 8, .load 0 10593 8⟩]) (hnw : Run.noWriteIn S' 22544 24 = true)
    {s xs leaf : List UInt8}
    (hLeaf : wotsLeaf r.seed (r.key l) s (r.layerSig l).counter (r.layerSig l).wots = some (xs, leaf))
    (hout : BytesAt m.dmem (r.off 10520) (1 :: (xs ++ leaf)))
    (hkey : keyOfMem m.dmem (r.off 22544) = r.key l) {kn : List (XReg × Nat)}
    (hkn : PtrRegs S' kn) {R : MachineState → Prop}
    (cont : ∀ m₂, Keep r m₂ → KnownOK r m₂ (ptrList kn) →
      BytesAt m₂.dmem (r.off 10520) (treeFold r.seed (r.key l) leaf (r.sig.path l)) →
      keyOfMem m₂.dmem (r.off 22544) = r.key l →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m₂, r.pc j'⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  obtain ⟨hxl, hleafl⟩ := wotsLeaf_lengths hLeaf
  have hlen : (1 :: (xs ++ leaf)).length = 91 := by simp [hxl, hleafl]
  refine r.treeFoldCall hp hpre hc hb hj hx hok hK hk (o := 10520) (s := 56) (kk := 22544)
    (l := 21248) (p := 9536 + 18 * sp) (n := n) h0 h1 h2 h3 h4 h5 hn1 hn2
    (by unfold Scratch; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have hleaf : BytesAt m₁.dmem (r.off 21248) leaf := by
    have h73 := bytesAt_slice hout 73 18 (by omega)
    rw [Run.off_add] at h73
    have hd : ((1 :: (xs ++ leaf)).drop 73).take 18 = leaf := by
      rw [show (1 :: (xs ++ leaf)).drop 73 = leaf by
        rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
        simp [hxl]]
      exact List.take_of_length_le (by omega)
    rw [hd] at h73
    exact r.copy18 hm₁ (o := 21248) (a := 10593) (by omega) (by simpa using hmem) hleafl
      (by simpa using h73)
  have hkey₁ : keyOfMem m₁.dmem (r.off 22544) = r.key l := by
    rw [r.keyKept hpre hK.1 (m' := m₁) (fun bs hl hb' ↦ hkb 22544 bs (by omega) (by rw [hl]; exact hnw) hb'),
      hkey]
  refine ⟨r.seed, r.key l, leaf, r.sig.path l, r.seed_eq hK₁.2.1, hkey₁, bytesOf_eq hleaf hleafl, ?_,
    fun m₂ hK₂ hS hKC hFold ↦ ?_⟩
  · rw [r.digests_paths hK₁.2.1 hsp, hpath]
  · refine cont m₂ hK₂ (knownOK_of_call hm₁ hS hkn) hFold ?_
    rw [r.keyKept hpre hK₁.1 (m' := m₂) (fun bs hl hb' ↦ hKC 22544 bs (by omega) (by omega) hb')]
    exact hkey₁

/-- **A copy of 18 bytes** by three loads and stores, the writes given by their bytes. -/
theorem Run.copy18' (r : Run) {m m₁ : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m₁) {o a : Nat} (ho : o + 18 ≤ 25776)
    (w1 : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 a 8, i))
    (w2 : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 0 (a + 8) 8, i))
    (w3 : ∀ i < 2, findWrite 0 (o + 16 + i) S.mem = some (.load 0 (a + 16) 2, i))
    {bs : List UInt8} (hl : bs.length = 18) (hs : BytesAt m.dmem (r.off a) bs) :
    BytesAt m₁.dmem (r.off o) bs := by
  have a1 := r.write_load hm (o := o) (a := a) (n := 8) (by omega) (by omega) w1
    (bs := bs.take 8) (bytesAt_take hs 8) (by simp; omega)
  have a2 := r.write_load hm (o := o + 8) (a := a + 8) (n := 8) (by omega) (by omega) w2
    (bs := (bs.drop 8).take 8) (by
      have := bytesAt_slice hs 8 8 (by omega)
      rwa [Run.off_add] at this) (by simp; omega)
  have a3 := r.write_load hm (o := o + 16) (a := a + 16) (n := 2) (by omega) (by omega) w3
    (bs := bs.drop 16) (by
      have := bytesAt_slice hs 16 2 (by omega)
      rw [Run.off_add] at this
      rwa [List.take_of_length_le (by simp; omega)] at this) (by simp; omega)
  have c1 := bytesAt_cat (r := r) (o := o) (n := 8) (p := bs.take 8)
    (q := (bs.drop 8).take 8) (by simp; omega) a1 a2
  have := bytesAt_cat (r := r) (o := o) (n := 16) (p := bs.take 8 ++ (bs.drop 8).take 8)
    (q := bs.drop 16) (by simp; omega) c1 a3
  rwa [show bs.take 8 ++ (bs.drop 8).take 8 ++ bs.drop 16 = bs by
    rw [show bs.drop 16 = (bs.drop 8).drop 8 by simp [List.drop_drop], List.append_assoc,
      List.take_append_drop, List.take_append_drop]] at this

instance decPtrRegs (S : SState) : ∀ kn : List (XReg × Nat), Decidable (PtrRegs S kn)
  | [] => isTrue trivial
  | (y, o) :: ks =>
    haveI := decPtrRegs S ks
    inferInstanceAs (Decidable (S.reg y = some (.ptr 0 o) ∧ calleeSaved y = true ∧ PtrRegs S ks))

end

end NativeRustcArm.SphincsVerifyProof
