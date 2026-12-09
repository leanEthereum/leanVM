module

public import NativeRustcArm.SphincsVerify.Fors.Inv
public import NativeRustcArm.SphincsVerify.Fors.Arith
public import NativeRustcArm.SphincsVerify.Fors.Open

/-!
# A tree's leaf (`b46` to `b51`)

From the loop's head: the leaf's address built at `22544` and hasher A cleared (`b46`, `memset`),
the seed, the address and the secret absorbed (`b47` to `b49`, `update`), the leaf hashed
(`b50`, `finalize`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash Native.Keccak
open NativeRustcArm.Sphincs.SphincsVerify

public section

variable {r : Run} [Host]

omit [Host] in
/-- Tree `c`'s leaf word, read from the leaves. -/
theorem leaf_word {c : Nat} {m : MachineData} (h : Ex r c m) (hc : c < 28) :
    BytesAt m.dmem (r.off (23848 + 8 * c)) (wordBytes (r.leafOf c).toUInt64) := by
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

/-- **Tree `c`'s head and the leaf's address** (`b46` and `memset`): from `Head`, `LeafSt` with
hasher A cleared at `b47`. -/
theorem leaf_s1 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : Head r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b47Offset ∧ LeafSt r c [] st.data) ⟨m, r.pc b46Offset⟩ := by
  obtain ⟨hK, hE, hc28, hR⟩ := h
  obtain ⟨h8, h9, h10, h11, h20, h21, h24, h25, h26, h28⟩ := hR
  have hk : KnownOK r m [(.X24, .ptr 0 23848), (.X21, .ptr 0 22544), (.X9, .lit 198),
      (.X10, .ptr 0 92), (.X11, .lit 3)] :=
    knownOK_ptr h24 (knownOK_ptr h21 (knownOK_lit h9 (knownOK_ptr h10 (knownOK_lit h11
      (knownOK_nil m)))))
  have hbs : r.BoundOK m [(.reg .X28, 28)] := by
    refine ⟨?_, trivial⟩
    show (m.regs.getXReg .X28).toBitVec.toNat < 28
    rw [h28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hc28
  have hleafx : (Sym.loadx 0 23848 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X28)) 8).eval
      (r.env m) = (r.leafOf c).toUInt64.toBitVec := by
    show (r.env m).load 0 (23848 + (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64
      (m.regs.getXReg .X28).toBitVec).toNat) 8 = _
    rw [h28, memExt3_toNat (by omega)]
    exact load_word (leaf_word hE hc28)
  have hleaf := r.leafOf_lt hc28
  refine Run.memsetCallG r hp hpre hc b46_in_code b46_next
    (k := [(.X24, .ptr 0 23848), (.X21, .ptr 0 22544), (.X9, .lit 198), (.X10, .ptr 0 92),
      (.X11, .lit 3)]) (bs := [(.reg .X28, 28)]) (ws := []) run_b46 (by decide) hK hk hbs
    (r.litOK_nil m) (by rfl) (by rfl) (by rfl) (by unfold Scratch; decide) ?_
  intro m₁ hm₁ hK₁ hkb m₂ hK₂ hS hkc hz
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  have hr19 : Run.RegIs m₁ .X19 (BitVec.ofNat 64 (r.leafOf c)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X19 _ rfl, hleafx]
    rfl
  have hr22 : Run.RegIs m₁ .X22 (r.off (92 + 198 * c)) := by
    unfold Run.RegIs
    rw [hm₁.regs .X22 _ rfl]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .X28).eval (r.env m))
      (BitVec.ofNat 64 198)) (r.base + BitVec.ofInt 64 92) = _
    rw [eval_reg, h28]
    exact bv_row r.base c 92 198
  have hadrs : BytesAt m₁.dmem (r.off 22544) (r.leafAdrs c) := by
    rw [Run.leafAdrs, r.forsNodeAdrs_eq']
    refine bytesAt_cat (n := 1) rfl ?_ (bytesAt_cat (n := 8) (length_be64' _) ?_
      (bytesAt_cat (n := 1) rfl ?_ (bytesAt_cat (n := 4) rfl ?_ (bytesAt_cat (n := 4) rfl ?_ ?_))))
    · exact write_bytes hm₁ (o := 22544) (n := 1) (v := .lit 0) (by omega) (by decide)
        (by show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0]; decide)
    · refine write_reg hm₁ (o := 22544 + 1) (n := 8) (x := .X8) (by omega) (by decide) ?_
      exact (bytes_word _).trans h8
    · exact write_bytes hm₁ (o := 22544 + 1 + 8) (n := 1) (v := .lit 3) (by omega) (by decide)
        (by show (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3]; decide)
    · refine write_reg hm₁ (o := 22544 + 1 + 8 + 1) (n := 4) (x := .X26) (by omega) (by decide) ?_
      rw [h26]
      exact bytes_kp _ r.leaf0_lt
    · exact write_bytes hm₁ (o := 22544 + 1 + 8 + 1 + 4) (n := 4) (v := .lit 0) (by omega)
        (by decide) (by show (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = be32 (Nat.toUInt32 0); decide)
    · have hv : (List.range 4).map (byteOf ((Sym.un .rev .W32 (Sym.bin .orr .W32
          (Sym.loadx 0 23848 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X28)) 8)
          (.un (.shift .LSL 10) .W32 (.reg .X28)))).eval (r.env m))) =
          be32 ((c <<< (10 - 0)) + r.leafOf c).toUInt32 := by
        show (List.range 4).map (byteOf (UnOp.apply .rev .W32 (BinOp.apply .orr .W32
          ((Sym.loadx 0 23848 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X28)) 8).eval (r.env m))
          (UnOp.apply (.shift .LSL 10) .W32 ((Sym.reg .X28).eval (r.env m)))))) = _
        rw [hleafx, eval_reg, h28]
        exact bytes_leafIdx hc28 hleaf
      exact write_bytes hm₁ (o := 22544 + 1 + 8 + 1 + 4 + 4) (n := 4) (v := _) (by omega)
        (by intro i hi; interval_cases i <;> rfl) hv
  refine .done _ ⟨rfl, hK₂, hE.of_out hOut, hc28, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact regIs_of_saved hS (by decide) hr19
  · exact regIs_of_saved hS (by decide) hr22
  · exact regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h28)
  · exact regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h26)
  · exact regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl)
  · exact regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h20)
  · exact regIs_of_saved hS (by decide) (regIs_ptr hm₁ rfl)
  · exact regIs_of_saved hS (by decide) (regIs_keep hm₁ rfl h25)
  · exact hkc _ _ (by rw [r.length_leafAdrs]; omega) (Or.inr (by decide)) hadrs
  · exact ⟨_, hz, Keccak.holds_new⟩

/-- **The seed absorbed** (`b47`, `update`). -/
theorem leaf_s2 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c [] m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b48Offset ∧ LeafSt r c r.seed st.data) ⟨m, r.pc b47Offset⟩ := by
  refine Run.updateCallG r hp hpre hc b47_in_code b47_next (k := []) (bs := []) (ws := [])
    run_b47 (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 10520) (b := 56)
    (n := 18) (by rfl) (by rfl) (by rfl) (by unfold Scratch; decide) (by decide) (by decide)
    (x := []) (bs' := r.seed) r.length_seed ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  refine ⟨⟨hh, hkb 10520 hh (by rw [hl]; omega) (by rw [hl]; decide) hb, hhold⟩,
    seed_mem hK₁.2.1, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  refine .done _ ⟨rfl, hK₂, h.ex.of_out hOut, h.hc, ?_, ?_, hh₂⟩
  · exact ((h.regs.of_block hm₁ (by unfold KeepsL; decide)).of_saved hS)
  · exact hkc _ _ (by rw [r.length_leafAdrs]; omega) (Or.inr (by decide))
      (hkb 22544 _ (by rw [r.length_leafAdrs]; omega) (by rw [r.length_leafAdrs]; decide) h.adrs)

/-- **The address absorbed** (`b48`, `update`). -/
theorem leaf_s3 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c r.seed m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b49Offset ∧ LeafSt r c (r.seed ++ r.leafAdrs c) st.data)
      ⟨m, r.pc b48Offset⟩ := by
  have hlen := r.length_leafAdrs c
  refine Run.updateCallG r hp hpre hc b48_in_code b48_next (k := []) (bs := []) (ws := [])
    run_b48 (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 10520) (b := 22544)
    (n := 22) (by rfl) (by rfl) (by rfl) (by unfold Scratch; decide) (by decide) (by decide)
    (x := r.seed) (bs' := r.leafAdrs c) hlen ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  have hadrs := hkb 22544 _ (by rw [hlen]; omega) (by rw [hlen]; decide) h.adrs
  refine ⟨⟨hh, hkb 10520 hh (by rw [hl]; omega) (by rw [hl]; decide) hb, hhold⟩, hadrs, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  refine .done _ ⟨rfl, hK₂, h.ex.of_out hOut, h.hc, ?_, ?_, hh₂⟩
  · exact ((h.regs.of_block hm₁ (by unfold KeepsL; decide)).of_saved hS)
  · exact hkc _ _ (by rw [hlen]; omega) (Or.inr (by decide)) hadrs

/-- **The secret absorbed** (`b49`, `update`), the opening's address saved at `40`. -/
theorem leaf_s4 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c (r.seed ++ r.leafAdrs c) m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b50Offset ∧
        LeafSt r c (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) st.data ∧
        r.WordAt st.data 40 (r.addr (92 + 198 * c))) ⟨m, r.pc b49Offset⟩ := by
  have hc28 := h.hc
  refine Run.updateCallR r hp hpre hc b49_in_code b49_next (k := []) (bs := []) (ws := [])
    run_b49 (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (a := 10520)
    (b := 92 + 198 * c + 180) (n := 18) (by rfl) ?_ (by rfl) (by unfold Scratch; decide)
    (by omega) (Or.inr (by omega)) (x := r.seed ++ r.leafAdrs c) (bs' := (r.openingOf c).secret)
    (r.length_secret hc28) ?_
  · intro m₁ hm₁
    unfold Run.RegIs
    rw [hm₁.regs .X1 _ rfl]
    show BinOp.apply .add .W64 ((Sym.reg .X22).eval (r.env m)) (BitVec.ofNat 64 180) = _
    rw [binadd64, eval_reg, h.regs.x22, Run.off_add]
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  have hadrs := hkb 22544 _ (by rw [r.length_leafAdrs]; omega)
    (by rw [r.length_leafAdrs]; decide) h.adrs
  have hw40 : r.WordAt m₁ 40 (r.addr (92 + 198 * c)) := by
    refine write_reg hm₁ (o := 40) (n := 8) (x := .X22) (by omega) (by decide) ?_
    rw [h.regs.x22]
    exact bytes_word _
  refine ⟨⟨hh, hkb 10520 hh (by rw [hl]; omega) (by rw [hl]; decide) hb, hhold⟩,
    r.secret_mem hK₁.2.1 hc28, ?_⟩
  intro m₂ hK₂ hS hkc hh₂
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  refine .done _ ⟨rfl, ⟨hK₂, h.ex.of_out hOut, h.hc, ?_, ?_, hh₂⟩, ?_⟩
  · exact ((h.regs.of_block hm₁ (by unfold KeepsL; decide)).of_saved hS)
  · exact hkc _ _ (by rw [r.length_leafAdrs]; omega) (Or.inr (by decide)) hadrs
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide)) hw40

/-- **The leaf hashed** (`b50`, `finalize`). -/
theorem leaf_s5 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafSt r c (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) m)
    (hw : r.WordAt m 40 (r.addr (92 + 198 * c))) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b51Offset ∧ LeafDone r c st.data) ⟨m, r.pc b50Offset⟩ := by
  refine Run.finalizeCallG r hp hpre hc b50_in_code b50_next (k := []) (bs := []) (ws := [])
    run_b50 (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) (o := 17360) (a := 10520)
    (by rfl) (by rfl) (by unfold Scratch; decide) (by decide) (by decide)
    (x := r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret) ?_
  intro m₁ hm₁ hK₁ hkb
  obtain ⟨hh, hb, hhold⟩ := h.hasher
  have hl := Keccak.length_of_holds hhold
  refine ⟨⟨hh, hkb 10520 hh (by rw [hl]; omega) (by rw [hl]; decide) hb, hhold⟩, ?_⟩
  intro m₂ hK₂ hS hkc hout
  have hOut : Out r m m₂ :=
    (Out.of_kb hkb (by decide)).trans (Out.of_kc hkc (Or.inr ⟨by decide, by decide⟩))
  refine .done _ ⟨rfl, hK₂, h.ex.of_out hOut, h.hc, ?_, ?_, hout⟩
  · exact ((h.regs.of_block hm₁ (by unfold KeepsL; decide)).of_saved hS)
  · exact hkc _ _ (by rw [length_wordBytes]; omega) (Or.inl (by rw [length_wordBytes]; decide))
      (hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) hw)

/-- **The node loop's set-up** (`b51`): the leaf as the value after no steps, at `b52`. -/
theorem leaf_s6 (hp : Placed code r.k) (hpre : r.Pre) {c : Nat} {m : MachineData}
    (h : LeafDone r c m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b52Offset ∧ LvlSt r c 0 st.data) ⟨m, r.pc b51Offset⟩ := by
  refine Run.frameFallG r hp hpre b51_in_code b51_next (by decide) (k := []) (bs := []) (ws := [])
    run_b51 (by decide) h.keep (knownOK_nil m) trivial (r.litOK_nil m) ?_
  intro m₁ hm₁ hK₁ hkb
  have hOut : Out r m m₁ := Out.of_kb hkb (by decide)
  have hcur : BytesAt m₁.dmem (r.off 17360) (r.forsUpTo c 0) := by
    have := hkb 17360 _ (by rw [Run.length_hashBytes']; omega) (by rw [Run.length_hashBytes']; decide) h.out
    have e : r.forsUpTo c 0 = (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret)).take 18 := rfl
    rw [e]
    exact bytesAt_prefix (q := (hashBytes (r.seed ++ r.leafAdrs c ++ (r.openingOf c).secret)).drop 18)
      (by rw [List.take_append_drop]; exact this)
  refine .done _ ⟨rfl, hK₁, h.ex.of_out hOut, h.hc, by decide, regIs_ptr hm₁ rfl,
    regIs_lit hm₁ rfl, regIs_keep hm₁ rfl h.regs.x19, regIs_keep hm₁ rfl h.regs.x28,
    regIs_keep hm₁ rfl h.regs.x26, regIs_keep hm₁ rfl h.regs.x20, regIs_keep hm₁ rfl h.regs.x25,
    ?_, hcur⟩
  · exact hkb 40 _ (by rw [length_wordBytes]; omega) (by rw [length_wordBytes]; decide) h.w40

end

end NativeRustcArm.SphincsVerifyProof.Fors
