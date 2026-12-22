module

public import NativeRustcX64.WotsLeaf.ChainSteps

/-!
# The chain loop's reads and writes outside the step's environment

`b7` reads the chain's digit and the signature's value and `b6` stores the chain's end at an
address indexed by the chain: their symbolic states have the indexed bytes as a region of their
own, region 0 a prefix of the frame (`Run.env2`). The signature's value (`Run.sig_at`), a frame
word loaded (`load0_word`), the bytes the two blocks write (`written_two`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem drop_take_one_c {x : List UInt8} {i : Nat} (hi : i < x.length) :
    (x.drop i).take 1 = [x.getD i 0] := by
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem load_one_c [Kraken.Labels] {env : Env} {r off : Nat} {b : UInt8}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) [b]) :
    env.load r off 1 = BitVec.ofNat 64 b.toNat := by
  rw [Env.load_of_bytesAt (n := 1) rfl h]
  show BitVec.ofInt 64 (0 * 256 + (b.toNat : Int)) = _
  simp

/-- A frame word loaded in an environment whose region 0 starts at the frame's base. -/
theorem load0_word [Kraken.Labels] {r : Run} {m : MachineData} {rest : List (BitVec 64 × Nat)}
    {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat} {w : UInt64}
    (h : BytesAt m.dmem (r.off o) (wordBytes w)) :
    (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).load 0 o 8 = w.toBitVec := by
  have h' : BytesAt (Env.ofMachine m ((r.off 0, n) :: rest) vars ret).mem0
      ((Env.ofMachine m ((r.off 0, n) :: rest) vars ret).base 0 + BitVec.ofNat 64 o) (wordBytes w) := by
    show BytesAt m.dmem (r.off 0 + BitVec.ofNat 64 o) _
    rw [Run.off_add, Nat.zero_add]
    exact h
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h', ofInt_ofBytes_wordBytes_c]

namespace Run

variable {r : Run} [Kraken.Labels]

omit [Kraken.Labels] in
theorem sig_getD (r : Run) {i : Nat} (hi : i < 40) :
    r.sig.getD i [] = bytesOf r.m0.dmem (r.sigPtr + BitVec.ofNat 64 (20 * i)) 20 := by
  simp [Run.sig, digestsOfMem, hi]

omit [Kraken.Labels] in
theorem length_sigGetD (r : Run) {i : Nat} (hi : i < 40) : (r.sig.getD i []).length = 20 := by
  rw [sig_getD r hi]
  simp [bytesOf]

/-- **The signature's chain value** `i` is the entry's, in a state of the frame. -/
theorem sig_at (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {i : Nat} (hi : i < 40) :
    BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 (20 * i)) (r.sig.getD i []) := by
  have hsg : Mapped r.m0.dmem r.sigPtr 800 := hpre.2.2.2.2.2.2.2.2.2.2.1
  have hnw : NoWrap r.sigPtr 800 := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hap : Apart r.sigPtr 800 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw' : r.sigPtr.toNat + 800 ≤ 2 ^ 64 := hnw
  have hadd : (r.sigPtr + BitVec.ofNat 64 (20 * i)).toNat = r.sigPtr.toNat + 20 * i := by
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
  have hmap : Mapped r.m0.dmem (r.sigPtr + BitVec.ofNat 64 (20 * i)) 20 := fun j hj ↦ by
    rw [addr_add_add_c]
    exact hsg (20 * i + j) (by omega)
  have h0 := NativeRustcX64.Hasher.bytesAt_bytesOf hmap
  rw [← sig_getD r hi] at h0
  have hl := length_sigGetD r hi
  refine r.bytesAt_entry hpre hF.2.2.1 h0 ?_ ?_
  · rw [hl]
    unfold Apart at hap ⊢
    rw [hadd]
    omega
  · rw [hl]
    unfold NoWrap at hnw ⊢
    rw [hadd]
    omega


/-- The environment of `b7` and `b6`: the frame's first `n` bytes and the 20 bytes at `a`. -/
abbrev env2 (r : Run) (n : Nat) (a : BitVec 64) (m : MachineData) : Env :=
  Env.ofMachine m [(r.off 0, n), (a, 20)] (fun _ ↦ 0) 0

/-- **The environment of `b7` and `b6` is well formed.** -/
theorem env2_wf (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem) {n : Nat}
    (hn : n ≤ 2408) {a : BitVec 64} (hm : Mapped m.dmem a 20) (hnw : NoWrap a 20)
    (hap : Apart (r.off 0) n a 20) : (r.env2 n a m).WF :=
  Env.wf_of ⟨⟨(r.frame_mapped hpre hk (a := 0) (n := n) (by omega)).1,
    (r.frame_mapped hpre hk (a := 0) (n := n) (by omega)).2⟩, ⟨hm, hnw⟩, trivial⟩
    (List.pairwise_pair.mpr hap)

omit [Kraken.Labels] in
theorem env2_region0 (n : Nat) (a : BitVec 64) (m : MachineData) :
    (r.env2 n a m).regions[0]? = some (r.base, n) := by
  simp [env2, Env.ofMachine, off_zero'_c]

omit [Kraken.Labels] in
theorem env2_region1 (n : Nat) (a : BitVec 64) (m : MachineData) :
    (r.env2 n a m).regions[1]? = some (a, 20) := rfl

theorem rsp_env2 {m : MachineData} (hF : r.Frame m) (n : Nat) (a : BitVec 64) :
    m.regs.get64 .rsp = (Sym.ptr 0 0).eval (r.env2 n a m) := by
  show m.regs.get64 .rsp = r.off 0 + BitVec.ofInt 64 0
  rw [off_add_ofInt_c 0 (b := 0) (by simp), off_zero'_c]
  exact hF.1

/-- **A block writing region 0 at `a .. a + n` and region 1** changes only those bytes. -/
theorem written_two {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) (hpre : r.Pre) {n0 : Nat} (h0 : env.regions[0]? = some (r.base, n0))
    {b1 : BitVec 64} {n1 : Nat} (h1 : env.regions[1]? = some (b1, n1)) {a n : Nat}
    (ha : a + n ≤ 2408)
    (hall : S.mem.all (fun w ↦ (w.r == 0 && (decide (a ≤ w.off) && decide (w.off + w.n ≤ a + n))) ||
      (w.r == 1 && decide (w.off + w.n ≤ n1))) = true) :
    SameOutside env.mem0 m'.dmem (fun p ↦ InRange (r.off a) n p ∨ InRange b1 n1 p) := by
  have hb := r.base_toNat hpre
  refine SameOutside.mono (hm.sameOutside hwf) fun p ⟨w, hw, b, sz, hbw, h1', h2'⟩ ↦ ?_
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hall
  rcases hall w hw with ⟨hr, g1, g2⟩ | ⟨hr, g⟩
  · rw [hr, h0] at hbw
    cases hbw
    have ho := r.off_toNat hpre (a := a) (by omega)
    left
    rw [Sym.inRange_iff (by rw [ho]; omega), ho]
    omega
  · rw [hr, h1] at hbw
    cases hbw
    right
    have := hwf.noWrap 1 b1 n1 h1
    rw [Sym.inRange_iff this]
    omega


theorem sig_apart (hpre : r.Pre) {i : Nat} (hi : i < 40) :
    Apart (r.sigPtr + BitVec.ofNat 64 (20 * i)) 20 (stackBelow r.m0 wotsLeafStack)
      (wotsLeafStack + 8) := by
  have hnw : NoWrap r.sigPtr 800 := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hap : Apart r.sigPtr 800 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) :=
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw' : r.sigPtr.toNat + 800 ≤ 2 ^ 64 := hnw
  have hadd : (r.sigPtr + BitVec.ofNat 64 (20 * i)).toNat = r.sigPtr.toNat + 20 * i := by
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
  unfold Apart at hap ⊢
  rw [hadd]
  omega

theorem sig_nowrap (hpre : r.Pre) {i : Nat} (hi : i < 40) :
    NoWrap (r.sigPtr + BitVec.ofNat 64 (20 * i)) 20 := by
  have hnw : NoWrap r.sigPtr 800 := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hnw' : r.sigPtr.toNat + 800 ≤ 2 ^ 64 := hnw
  have hadd : (r.sigPtr + BitVec.ofNat 64 (20 * i)).toNat = r.sigPtr.toNat + 20 * i := by
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
  unfold NoWrap
  rw [hadd]
  omega

theorem sig_mapped (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem) {i : Nat}
    (hi : i < 40) : Mapped m.dmem (r.sigPtr + BitVec.ofNat 64 (20 * i)) 20 := fun j hj ↦ by
  have hsg : Mapped r.m0.dmem r.sigPtr 800 := hpre.2.2.2.2.2.2.2.2.2.2.1
  rw [addr_add_add_c]
  exact hk _ (hsg (20 * i + j) (by omega))

variable {x : List UInt8}

omit [Kraken.Labels] in
/-- **The chain loop's changes to the frame's bytes** that miss the key's words, the digits and the
output's, signature's and seed's addresses keep `ChainKeep`. -/
theorem ChainKeep.of_out (hx : x.length = 40) {m m' : MachineData} (h : r.ChainKeep x m)
    {R : BitVec 64 → Prop} (hout : SameOutside m.dmem m'.dmem R)
    (hR : ∀ o, o < 2408 → ((7 ≤ o ∧ o < 48) ∨ (144 ≤ o ∧ o < 232) ∨ (352 ≤ o ∧ o < 360)) →
      ¬R (r.off o)) : r.ChainKeep x m' := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h
  have hk : ∀ {o : Nat} {bs : List UInt8}, ((7 ≤ o ∧ o + bs.length ≤ 48) ∨
      (144 ≤ o ∧ o + bs.length ≤ 232) ∨ (352 ≤ o ∧ o + bs.length ≤ 360)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun {o} {bs} ho h ↦
    bytesAt_of_sameOutside h hout fun i hi hp ↦ by
      rw [Run.off_add] at hp
      exact hR (o + i) (by omega) (by omega) hp
  have W : ∀ (o : Nat) (v : UInt64), ((144 ≤ o ∧ o + 8 ≤ 232) ∨ (352 ≤ o ∧ o + 8 ≤ 360)) →
      r.WordAt m o v → r.WordAt m' o v := fun o v ho h ↦
    hk (by rw [NativeRustc.length_wordBytes]; omega) h
  refine ⟨hk (by omega) k1, W 352 _ (by omega) k2, W 184 _ (by omega) k3, W 192 _ (by omega) k4,
    hk (by simp) k5, hk (by simp) k6, hk (by simp [length_be32_c]) k7,
    hk (by simp [length_be32_c]) k8, hk (by simp [length_be64_c]) k9,
    hk (by simp [length_be64_c]) k10⟩

end Run

end

end NativeRustcX64.WotsLeafProof
