module

public import NativeRustcX64.TreeFold.Inv

/-!
# `tree_fold`'s prologue (x86-64)

`b0` pushes the callee-saved registers, spills the arguments, copies the leaf into the frame
(offset 24), the key's layer byte (23), and loads the leaf index (RBX) and the swapped tree (R12):
`Inv m0 0 (leafOf m0)` at the loop head.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

theorem stack_frame' {s : BitVec 64} {i : Nat} :
    s - BitVec.ofNat 64 1264 + BitVec.ofNat 64 (672 + i) = s - 592#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

/-- The frame is data memory at the entry. -/
theorem mapped_frame [Labels] {m0 : MachineData} (hpre : TreeFoldPre m0) :
    Mapped m0.dmem (fr m0) 600 := fun i hi => by
  have := hpre.2.2.1.2.2 (672 + i) (by show 672 + i < 1264 + 8; omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 treeFoldStack + BitVec.ofNat 64 (672 + i) =
    fr m0 + BitVec.ofNat 64 i from stack_frame'] at this

/-- Three regions, the last two read-only, the first apart from both, form a well-formed
environment. -/
theorem wfRo3 {m : MachineData} {A B C : BitVec 64} {a b c : Nat} {vs : Nat → BitVec 64}
    {ret : BitVec 64} (hA : Mapped m.dmem A a ∧ NoWrap A a) (hB : Mapped m.dmem B b ∧ NoWrap B b)
    (hC : Mapped m.dmem C c ∧ NoWrap C c) (hAB : Apart A a B b) (hAC : Apart A a C c) :
    ({ Env.ofMachine m [(A, a), (B, b), (C, c)] vs ret with roRegions := [1, 2] } : Env).WFRo := by
  refine Env.wf_of_ro ⟨hA, hB, hC, trivial⟩ ?_
  intro r r' b₁ b₂ n₁ n₂ hr hne h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  match r, r' with
  | 0, 0 => exact absurd rfl hne
  | 0, 1 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; exact hAB
  | 0, 2 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; exact hAC
  | 1, _ => exact absurd rfl hr.1
  | 2, _ => exact absurd rfl hr.2
  | r + 3, _ => simp at h1
  | 0, r' + 3 => simp at h2

theorem ofNat_leNat_lt {l : List UInt8} (h : l.length ≤ 8) : leNat l < 2 ^ 64 := by
  have := leNat_lt l
  have h2 : (256 : Nat) ^ l.length ≤ 2 ^ 64 :=
    le_trans (Nat.pow_le_pow_right (by decide) h) (by decide)
  omega

/-- The frame below the return address is in the stack. -/
theorem stk_of_frame {m0 : MachineData} (g : Geo m0) {p : BitVec 64}
    (h : (fr m0).toNat ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 592) : Stk m0 p := by
  rw [stk_iff g]
  have := fr_toNat g
  have := g.s
  omega

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])

/-- **The prologue** reaches the loop head with `Inv m0 0 (leafOf m0)`. -/
theorem prologue_spec (hp : Placed code k) {m0 : MachineData} (hpre : TreeFoldPre m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b1Offset) ∧ Inv m0 0 0 (leafOf m0) st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  have hmapF := mapped_frame hpre
  obtain ⟨-, -, -, -, hmo, hno, hms, hns, hmk, hnk, hml, hnl, hmp, hnp, -⟩ := hpre
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  have hFk : Apart (fr m0) 600 (kAt m0) 24 := by
    unfold Apart; have := g.kst; have := g.s; omega
  have hFl : Apart (fr m0) 600 (lAt m0) 18 := by
    unfold Apart; have := g.lst; have := g.s; omega
  let env : Env := { Env.ofMachine m0 [(fr m0, 600), (kAt m0, 24), (lAt m0, 18)] (fun _ => 0)
      (Host.addrOf (k + b0Offset + b0.length)).toBitVec with roRegions := [1, 2] }
  have hwf : env.WFRo := wfRo3 (m := m0) (vs := fun _ => 0)
    (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec) ⟨hmapF, hFnw⟩ ⟨hmk, hnk⟩ ⟨hml, hnl⟩ hFk hFl
  have hm : Match env entryS m0 := by
    refine match_ofMachine_ro (m := m0) (sregions := [600, 24, 18])
      (known := [(.rsp, .ptr 0 592), (.rdx, .ptr 1 0), (.rcx, .ptr 2 0)]) (labels := [])
      (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial
      trivial
    · show rspOf m0 = rspOf m0 - 592#64 + BitVec.ofInt 64 592
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m0 .rdx = kAt m0 + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
    · show reg m0 .rcx = lAt m0 + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
  refine exec_then_ro (hb0 hp) run_b0 hwf (fun _ h => nomatch h) hm fun st1 hm1 hpc1 => ?_
  have hl0 := b0_mem
  rw [after_eq run_b0] at hl0
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hbase1 : env.base 1 = kAt m0 := rfl
  have hbase2 : env.base 2 = lAt m0 := rfl
  have hmem0 : env.mem0 = m0.dmem := rfl
  have hsame : SameOutside m0.dmem st1.data.dmem (Stk m0) := by
    intro p hp
    refine hm1.get?_mem0_ro hwf fun hw => hp ?_
    have := written_lim (m := m0) (r := 0) (h := fr m0) (sz := 600) (lim := 592) (rs := env.regions)
      (vs := env.vars) (ret := env.ret) hb0r hl0 hw
    exact stk_of_frame g this
  have hkept : Kept m0.dmem st1.data.dmem := hm1.kept_ro hwf
  have hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 600 →
      (∀ i < n, findWrite 0 (o + i) (after b0 entryS).mem = some (v, i)) →
      BytesAt st1.data.dmem (fr m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
    fun hle hw => by
      rw [after_eq run_b0] at hw
      exact hm1.bytesAt_write hb0r hle hw
  have hld : ∀ r off n, env.load r off n =
      BitVec.ofNat 64 (leNat (bytesOf m0.dmem (env.base r + BitVec.ofNat 64 off) n)) :=
    fun r off n => load_eq_leNat env r off n
  have hoff : b0Offset + b0.length = b1Offset := by decide +kernel
  refine Eventually.done _ ⟨?_, ?_⟩
  · simpa only [PcOk, Nat.add_assoc, hoff] using hpc1
  exact {
    rsp := hm1.regs .rsp _ rfl
    rbp := hm1.regs .rbp _ rfl
    r14 := hm1.regs .r14 _ rfl
    r15 := by
      refine (hm1.regs .r15 (.reg .r8) rfl).trans ?_
      show m0.regs.get64 .r8 = pAt m0 + BitVec.ofNat 64 (18 * 0)
      simp [pAt]
    r13 := hm1.regs .r13 _ rfl
    rbx := by
      refine (hm1.regs .rbx (.load 1 16 4) rfl).trans ?_
      show env.load 1 16 4 = _
      rw [hld]
      rfl
    r12 := by
      refine (hm1.regs .r12 (.un .bswap .W64 (.load 1 8 8)) rfl).trans ?_
      show UnOp.apply .bswap .W64 (env.load 1 8 8) = _
      rw [hld]
      rfl
    same := hsame
    kept := hkept
    pushes := fun p hp => by
      have hle : p.1 + 8 ≤ 600 := by
        simp only [pushSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hwrite (o := p.1) (n := 8) (v := .reg p.2) hle (b0_pushes p hp)
    layer := by
      have h := hwrite (o := 23) (n := 1) (v := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 0 1)))
        (by decide) b0_layer
      have e : (List.range 1).map (byteOf (Sym.eval env
          (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 0 1))))) = [layerB m0] := by
        show [byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0] = _
        rw [byteOf_trunc _ _ _ (by decide), byteOf_zext _ _ _ _ (by decide) (by decide), hld,
          byteOf_leNat_one (by simp [length_bytesOf])]
        rw [hbase1, BitVec.add_zero]
        rfl
      rw [e] at h
      exact h
    curB := by
      have e1 : (List.range 8).map (byteOf (Sym.eval env (.load 2 0 8))) =
          ((leafOf m0).drop 0).take 8 := by
        show (List.range 8).map (byteOf (env.load 2 0 8)) = _
        rw [map_byteOf_load env (N := 18) (by omega) (by omega)]; rfl
      have e2 : (List.range 8).map (byteOf (Sym.eval env (.load 2 8 8))) =
          ((leafOf m0).drop 8).take 8 := by
        show (List.range 8).map (byteOf (env.load 2 8 8)) = _
        rw [map_byteOf_load env (N := 18) (by omega) (by omega)]; rfl
      have e3 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.load 2 16 2)))) =
          ((leafOf m0).drop 16).take 2 := by
        show (List.range 2).map (byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32
          (env.load 2 16 2)))) = _
        rw [List.map_congr_left fun t ht => byteOf_tz16 _ (List.mem_range.mp ht),
          map_byteOf_load env (N := 18) (by omega) (by omega)]; rfl
      have p1 := hwrite (o := 24) (n := 8) (v := .load 2 0 8) (by decide) b0_c24
      have p2 := hwrite (o := 32) (n := 8) (v := .load 2 8 8) (by decide) b0_c32
      have p3 := hwrite (o := 40) (n := 2) (v := tz16 (.load 2 16 2)) (by decide) b0_c40
      rw [e1] at p1
      rw [e2] at p2
      rw [e3] at p3
      exact bytesAt_three (length_bytesOf ..) p1 p2 (by rw [BitVec.add_assoc]; rfl) p3
        (by rw [BitVec.add_assoc]; rfl)
    curlen := length_bytesOf ..
    outP := hwrite (o := 64) (n := 8) (v := .reg .rdi) (by decide) b0_o
    seedP := hwrite (o := 72) (n := 8) (v := .reg .rsi) (by decide) b0_s
    nP := hwrite (o := 80) (n := 8) (v := .reg .r9) (by decide) b0_n }

end

end NativeRustcX64.TreeFold
