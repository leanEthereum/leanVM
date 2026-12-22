module

public import NativeRustcArm.SphincsVerify.Fors.Inv
public import NativeRustcArm.SphincsVerify.Fors.Arith
public import NativeRustcArm.SphincsVerify.Fors.Open
public meta import NativeRustcArm.SphincsVerify.Fors.Wrap
public meta import NativeRustcArm.SphincsVerify.Frame
public meta import NativeRustcArm.SphincsVerify.Step

/-!
# A tree's leaf (`b33` to `b38`)

From the loop's head: the leaf's index saved at `64`, the leaf's address built at `15256` and hasher
A cleared (`b33`, `memset`), the seed, the address and the secret absorbed (`b34` to `b36`,
`update`, the opening's address saved at `56`), the leaf hashed (`b37`, `finalize`), the node loop's
height set (`b38`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash Native.Keccak
open NativeRustcArm.Sphincs.SphincsVerify

public section

variable {r : Run} [Host]

omit [Host] in
/-- Tree `c`'s leaf word, read from the leaves. -/
theorem leaf_word {c : Nat} {m : MachineData} (h : Ex r c m) (hc : c < 17) :
    BytesAt m.dmem (r.off (14464 + 8 * c)) (wordBytes (r.leafOf c).toUInt64) := by
  have h1 := bytesAt_slice' h.leaves (8 * c) 8
  have hl := r.leaves_length
  have e : ((wordsBytes (r.leaves.map Nat.toUInt64)).drop (8 * c)).take 8 =
      wordBytes (r.leafOf c).toUInt64 := by
    have := drop_take_flatten' (n := 8) ((r.leaves.map Nat.toUInt64).map wordBytes)
      (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨w, _, rfl⟩ := hx; exact length_wordBytes w)
      (i := c) (k := 0) (m := 8) (by simp [hl]; omega) (by omega)
    simp only [Nat.add_zero, List.getElem_map, List.drop_zero] at this
    have e2 : wordsBytes (r.leaves.map Nat.toUInt64) =
        ((r.leaves.map Nat.toUInt64).map wordBytes).flatten := rfl
    rw [e2, this]
    simp only [Run.leafOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show c < r.leaves.length by omega), Option.getD_some]
    exact List.take_of_length_le (by rw [length_wordBytes])
  rw [e] at h1
  exact h1

/-- **Tree `c`'s head and the leaf's address** (`b33` and `memset`): from `Head`, `LeafSt` with
hasher A cleared at `b34`. -/
theorem leaf_s1 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : Head r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b34Offset ∧ LeafSt r c [] st.data) ⟨m, r.pc b33Offset⟩ := by
  obtain ⟨hK, hE, hc17, hR⟩ := h
  obtain ⟨h9, h19, h20, h21, h22, h23, h24, h25, h26⟩ := hR
  have hk : KnownOK r m [(.X25, .ptr 0 14464), (.X21, .ptr 0 15256), (.X9, .lit 220),
      (.X26, .lit 3)] :=
    knownOK_ptr h25 (knownOK_ptr h21 (knownOK_lit h9 (knownOK_lit h26 (knownOK_nil m))))
  have hbs : r.BoundOK m [(.reg .X19, 17)] := by
    refine ⟨?_, trivial⟩
    show (m.regs.getXReg .X19).toBitVec.toNat < 17
    rw [h19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hc17
  have hleafx : (Sym.loadx 0 14464 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X19)) 8).eval
      (r.env m) = (r.leafOf c).toUInt64.toBitVec := by
    show (r.env m).load 0 (14464 + (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64
      (m.regs.getXReg .X19).toBitVec).toNat) 8 = _
    rw [h19, memExt3_toNat (by omega)]
    exact r.load_word (leaf_word hE hc17)
  have hleaf := r.leafOf_lt hc17
  have h23' : BeIn r m .X23 := h23
  refine Run.memsetCallG r hp hpre hc b33_in_code b33_next
    (k := [(.X25, .ptr 0 14464), (.X21, .ptr 0 15256), (.X9, .lit 220), (.X26, .lit 3)])
    (bs := [(.reg .X19, 17)]) (ws := []) run_b33 (by native_decide) hK hk hbs
    (r.litOK_nil m) (by rfl) (by rfl) (by rfl) (by unfold Scratch; native_decide) ?_
  intro m₁ hm₁ hK₁ hkb m₂ hK₂ hS hkc hz
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by native_decide)).trans (Out.of_kc hkc (Or.inr (Or.inl ⟨by native_decide, by decide⟩)))
  have hr25 : Run.RegIs m₁ .X25 (r.off (732 + 220 * c)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X25 _ rfl]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .X19).eval (r.env m))
      (BitVec.ofNat 64 220)) ((r.env m).load 0 48 8) = _
    rw [eval_reg, h19, r.load_word hE.words.2]
    exact bv_row' r.base c 732 220
  have hw64 : r.WordAt m₁ 64 (r.leafOf c).toUInt64 := by
    refine r.write_bytes hm₁ (o := 64) (n := 8)
      (v := Sym.loadx 0 14464 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X19)) 8) (by omega)
      (by native_decide) ?_
    rw [hleafx]
    exact bytes_word _
  have hadrs : BytesAt m₁.dmem (r.off 15256) (r.leafAdrs c) := by
    rw [Run.leafAdrs, r.forsNodeAdrs_eq']
    refine bytesAt_cat (n := 1) rfl ?_ (bytesAt_cat (n := 8) (length_be64' _) ?_
      (bytesAt_cat (n := 1) rfl ?_ (bytesAt_cat (n := 4) rfl ?_ (bytesAt_cat (n := 4) rfl ?_ ?_))))
    · exact r.write_bytes hm₁ (o := 15256) (n := 1) (v := .lit 0) (by omega) (by native_decide)
        (by show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0]; native_decide)
    · refine write_reg hm₁ (o := 15256 + 1) (n := 8) (x := .X23) (by omega) (by native_decide) ?_
      exact (bytes_word _).trans h23
    · exact r.write_bytes hm₁ (o := 15256 + 1 + 8) (n := 1) (v := .lit 3) (by omega) (by native_decide)
        (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; native_decide)
    · refine write_reg hm₁ (o := 15256 + 1 + 8 + 1) (n := 4) (x := .X22) (by omega) (by native_decide) ?_
      rw [h22]
      exact bytes_kp _ r.leaf0_lt_byte
    · exact r.write_bytes hm₁ (o := 15256 + 1 + 8 + 1 + 4) (n := 4) (v := .lit 0) (by omega)
        (by native_decide) (by show (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = be32 (Nat.toUInt32 0); native_decide)
    · have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .orr .W32
          (Sym.loadx 0 14464 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X19)) 8)
          (.un (.shift .LSL 10) .W32 (.reg .X19)))).eval (r.env m))) =
          be32 ((c <<< (10 - 0)) + r.leafOf c).toUInt32 := by
        show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
          ((Sym.loadx 0 14464 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X19)) 8).eval (r.env m))
          (UnOp.apply (.shift .LSL 10) .W32 ((Sym.reg .X19).eval (r.env m)))))) = _
        rw [hleafx, eval_reg, h19]
        exact bytes_leafIdx hc17 hleaf
      exact r.write_bytes hm₁ (o := 15256 + 1 + 8 + 1 + 4 + 4) (n := 4) (v := _) (by omega)
        (by intro i hi; interval_cases i <;> rfl) hv
  refine .done _ ⟨rfl, hK₂, hE.of_out hOut, hc17,
    ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact regIs_of_saved hS (by native_decide) (regIs_keep hm₁ rfl h20)
  · exact regIs_of_saved hS (by native_decide) (regIs_keep hm₁ rfl h24)
  · exact regIs_of_saved hS (by native_decide) (regIs_keep hm₁ rfl h19)
  · exact regIs_of_saved hS (by native_decide) (regIs_ptr hm₁ rfl)
  · exact regIs_of_saved hS (by native_decide) (regIs_keep hm₁ rfl h22)
  · exact BeIn.of_saved hS (by native_decide) (BeIn.keep (r := r) hm₁ rfl h23')
  · exact regIs_of_saved hS (by native_decide) hr25
  · exact regIs_of_saved hS (by native_decide) (regIs_lit hm₁ rfl)
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; native_decide)) hw64
  · exact hkc _ _ (by rw [r.length_leafAdrs]; omega) (Or.inr (by native_decide)) hadrs
  · exact ⟨_, hz, Keccak.holds_new⟩

/-- What a leaf's call keeps: its registers, the leaf's index and address. -/
theorem LeafSt.after {c : Nat} {x : List UInt8} {m m₁ m₂ : MachineData} {S : SState}
    (h : LeafSt r c x m) (hm₁ : Match (r.env m) S m₁) (hkb : KB r S m m₁) (hk : KeepsL S)
    (hw : winOK S = true) (h64 : Run.noWriteIn S 64 8 = true)
    (hA : Run.noWriteIn S 15256 22 = true) (hK₂ : Keep r m₂) (hS : Saved m₁ m₂)
    (hkc : KC r m₁ m₂ 7512 344) {y : List UInt8} (hh : HasherAt r m₂ 7512 y) :
    LeafSt r c y m₂ := by
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb hw).trans (Out.of_kc hkc (Or.inr (Or.inl ⟨by native_decide, by decide⟩)))
  refine ⟨hK₂, h.ex.of_out hOut, h.hc, (h.regs.of_block hm₁ hk).of_saved hS, ?_, ?_, hh⟩
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; native_decide))
      (hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; exact h64) h.w64)
  · exact hkc _ _ (by rw [r.length_leafAdrs]; omega) (Or.inr (by native_decide))
      (hkb 15256 _ (by rw [r.length_leafAdrs]; omega) (by rw [r.length_leafAdrs]; exact hA) h.adrs)

/-- **The seed absorbed** (`b34`, `update`). -/
theorem leaf_s2 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c [] m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b35Offset ∧ LeafSt r c r.seed st.data) ⟨m, r.pc b34Offset⟩ := by
  refine Run.updateCallG r hp hpre hc b34_in_code b34_next (k := []) (bs := []) (ws := [])
    run_b34 (by native_decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 7512) (b := 72)
    (n := 20) (by rfl) (by rfl) (by rfl) (by unfold Scratch; native_decide) (by native_decide) (by native_decide)
    (x := []) (bs' := r.seed) r.length_seed ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  refine ⟨⟨hh, hkb 7512 hh (by rw [hl]; omega) (by rw [hl]; native_decide) hb, hhold⟩,
    seed_mem hK₁.2.1, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  exact .done _ ⟨rfl, h.after hm₁ hkb (by unfold KeepsL KeepsF; native_decide) (by native_decide) (by native_decide)
    (by native_decide) hK₂ hS hkc hh₂⟩

/-- **The address absorbed** (`b35`, `update`). -/
theorem leaf_s3 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c r.seed m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b36Offset ∧ LeafSt r c (r.seed ++ r.leafAdrs c) st.data)
      ⟨m, r.pc b35Offset⟩ := by
  have hlen := r.length_leafAdrs c
  refine Run.updateCallG r hp hpre hc b35_in_code b35_next (k := []) (bs := []) (ws := [])
    run_b35 (by native_decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 7512) (b := 15256)
    (n := 22) (by rfl) (by rfl) (by rfl) (by unfold Scratch; native_decide) (by native_decide) (by native_decide)
    (x := r.seed) (bs' := r.leafAdrs c) hlen ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  refine ⟨⟨hh, hkb 7512 hh (by rw [hl]; omega) (by rw [hl]; native_decide) hb, hhold⟩,
    hkb 15256 _ (by rw [hlen]; omega) (by rw [hlen]; native_decide) h.adrs, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  exact .done _ ⟨rfl, h.after hm₁ hkb (by unfold KeepsL KeepsF; native_decide) (by native_decide) (by native_decide)
    (by native_decide) hK₂ hS hkc hh₂⟩

/-- **The secret absorbed** (`b36`, `update`), the opening's address saved at `56`. -/
theorem leaf_s4 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c (r.seed ++ r.leafAdrs c) m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b37Offset ∧
        LeafSt r c (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) st.data ∧
        r.WordAt st.data 56 (r.addr (732 + 220 * c))) ⟨m, r.pc b36Offset⟩ := by
  have hc17 := h.hc
  refine Run.updateCallR r hp hpre hc b36_in_code b36_next (k := []) (bs := []) (ws := [])
    run_b36 (by native_decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 7512)
    (b := 732 + 220 * c + 200) (n := 20) (by rfl) ?_ (by rfl) (by unfold Scratch; native_decide)
    (by omega) (Or.inr (by omega)) (x := r.seed ++ r.leafAdrs c) (bs' := (r.openingOf c).secret)
    (r.length_secret hc17) ?_
  · intro m₁ hm₁
    unfold Run.RegIs
    rw [hm₁.regs .X1 _ rfl]
    show BinOp.apply .add .W64 ((Sym.reg .X25).eval (r.env m)) (BitVec.ofNat 64 200) = _
    rw [binadd64, eval_reg, h.regs.x25, Run.off_add]
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  have hw56 : r.WordAt m₁ 56 (r.addr (732 + 220 * c)) := by
    refine write_reg hm₁ (o := 56) (n := 8) (x := .X25) (by omega) (by native_decide) ?_
    rw [h.regs.x25]
    exact bytes_word _
  refine ⟨⟨hh, hkb 7512 hh (by rw [hl]; omega) (by rw [hl]; native_decide) hb, hhold⟩,
    r.secret_mem hK₁.2.1 hc17, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  refine .done _ ⟨rfl, h.after hm₁ hkb (by unfold KeepsL KeepsF; native_decide) (by native_decide) (by native_decide)
    (by native_decide) hK₂ hS hkc hh₂, ?_⟩
  exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; native_decide)) hw56

/-- **The leaf hashed** (`b37`, `finalize`). -/
theorem leaf_s5 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) m)
    (hw : r.WordAt m 56 (r.addr (732 + 220 * c))) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b38Offset ∧ LeafDone r c st.data) ⟨m, r.pc b37Offset⟩ := by
  refine Run.finalizeCallG r hp hpre hc b37_in_code b37_next (k := []) (bs := []) (ws := [])
    run_b37 (by native_decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (o := 11256) (a := 7512)
    (by rfl) (by rfl) (by unfold Scratch; native_decide) (by native_decide) (by native_decide)
    (x := r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  refine ⟨⟨hh, hkb 7512 hh (by rw [hl]; omega) (by rw [hl]; native_decide) hb, hhold⟩, ?_⟩
  intro m₂ hK₂ hS hkc hout
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by native_decide)).trans (Out.of_kc hkc (Or.inr (Or.inl ⟨by native_decide, by decide⟩)))
  refine .done _ ⟨rfl, hK₂, h.ex.of_out hOut, h.hc,
    ((h.regs.of_block hm₁ (by unfold KeepsL KeepsF; native_decide)).of_saved hS), ?_, ?_, hout⟩
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; native_decide))
      (hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; native_decide) hw)
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; native_decide))
      (hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; native_decide) h.w64)

/-- **The node loop's set-up** (`b38`): the leaf as the value after no steps, at `b39`. -/
theorem leaf_s6 (hp : Placed code r.k) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafDone r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b39Offset ∧ LvlSt r c 0 st.data) ⟨m, r.pc b38Offset⟩ := by
  refine Run.frameFallG r hp hpre b38_in_code b38_next (by native_decide) (k := []) (bs := []) (ws := [])
    run_b38 (by native_decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by native_decide)
  have hcur : BytesAt m₁.dmem (r.off 11256) (r.forsUpTo c 0) := by
    have := hkb 11256 _ (by rw [length_hashBytes]; omega) (by rw [length_hashBytes]; native_decide) h.out
    have e : r.forsUpTo c 0 =
        (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret)).take 20 := rfl
    rw [e]
    exact bytesAt_prefix (q := (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret)).drop 20)
      (by rw [List.take_append_drop]; exact this)
  refine .done _ ⟨rfl, hK₁, h.ex.of_out hOut, h.hc, by native_decide,
    h.regs.fix.of_block hm₁ (by unfold KeepsF; native_decide), regIs_keep hm₁ rfl h.regs.x19,
    regIs_keep hm₁ rfl h.regs.x22, h.regs.x23.keep hm₁ rfl, regIs_lit hm₁ rfl,
    regIs_keep hm₁ rfl h.regs.x26, ?_, ?_, hcur⟩
  · exact hkb 56 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; native_decide) h.w56
  · exact hkb 64 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; native_decide) h.w64

end

end NativeRustcArm.SphincsVerifyProof.Fors
