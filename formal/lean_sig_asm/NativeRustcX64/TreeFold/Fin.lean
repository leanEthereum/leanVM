module

public import NativeRustcX64.TreeFold.Iter2

/-!
# One level of `tree_fold`, third part: `finalize` and the loop's end (x86-64)

`b5` finalizes the hasher into the frame's offset 128: the 32 bytes of Keccak-256 of what was
absorbed (`b5_spec`). `b6` moves the first 18 into the running value, advances the path and tests the
counter (`b6_spec`).
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold LeanVM.Protocol.KeccakHash Native.Keccak Native.Keccak.Proof

public section

theorem length_hashBytes' (a : List UInt8) : (Keccak.hashBytes a).length = 32 := by
  rw [Keccak.hashBytes, show digestBytes (keccak256 a) = wordsBytes (keccak256 a).toList from rfl,
    length_wordsBytes]
  simp

theorem add18 (p : BitVec 64) (z : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18) (p + BitVec.ofNat 64 (18 * z)) =
      p + BitVec.ofNat 64 (18 * (z + 1)) := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [show 18 * (z + 1) = 18 * z + 18 by omega, BitVec.ofNat_add,
    BitVec.add_comm (BitVec.ofNat 64 18) (p + _), BitVec.add_assoc]

variable [Host] {k : Nat}

/-- **`b5`**: `finalize(frame + 128, hasher)`. -/
theorem b5_spec (hp : Placed code k)
    (hfinal : Spec (Labels.label NativeRustcX64.Common.Finalize.entryLabel) FinalizePre FinalizePost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur a : List UInt8}
    (hmid : Mid m0 z cur a m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b6Offset) ∧ Inv m0 z (z + 1) cur st.data ∧
        BytesAt st.data.dmem (fr m0 + 128#64) (Keccak.hashBytes a))
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := fr_toNat g
  have hinv := hmid.inv
  have hk := hinv.kept
  have hmapF : Mapped m.dmem (fr m0) 600 := fun i hi => hk _ (mapped_frame hpre i hi)
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  let env : Env := Env.ofMachine m [(fr m0, 600)] (fun _ => 0)
    (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env midS m := by
    refine match_ofMachine (m := m) (regions := [(fr m0, 600)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + b5Offset + b5.length)).toBitVec) (sregions := [600])
      (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨hinv.rsp, hinv.rbp, trivial⟩ trivial trivial trivial
  refine exec_then (hb5 hp) run_b5 hwf (fun _ _ => rfl) hm fun st hm1 hpc1 => ?_
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hmem0 : ∀ w ∈ (after b5 midS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := b5_mem
  have hWr : ∀ p, Written env (after b5 midS) p → Stk m0 p ∧ ¬InvSlot m0 p := by
    intro p hw
    obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
    exact zone_ok g (lo := o) (hi := o + n) ⟨h1, by omega⟩ (by omega) (by omega)
  rw [after_eq run_b5] at hmem0 hWr
  have hsame1 := hm1.sameOutside hwf
  have hkst : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hk0 : Kept m0.dmem st.data.dmem := fun p hp => hkst p (hinv.kept p hp)
  have hs0 : SameOutside m0.dmem st.data.dmem (Stk m0) := fun p hp => by
    rw [hsame1 p fun h => hp (hWr p h).1]; exact hinv.same p hp
  have hrsp : reg st.data .rsp = fr m0 := by
    refine (hm1.regs .rsp (.ptr 0 0) rfl).trans ?_
    show fr m0 + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  have hrdi : reg st.data .rdi = fr m0 + 128#64 := hm1.regs .rdi (.ptr 0 128) rfl
  have hrsi : reg st.data .rsi = fr m0 + 200#64 := hm1.regs .rsi (.ptr 0 200) rfl
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have hh1 : (fr m0 + 128#64).toNat = (fr m0).toNat + 128 := toNat_add_ofNat' (by omega)
  have hha : Keccak.HasherHolds (bytesOf st.data.dmem (fr m0 + 200#64) 344) a := by
    rw [bytesOf_congr (d := m.dmem) (fun i hi => hsame1 _ fun hw => ?_)]
    · exact hmid.hold
    · obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
      rw [add_ofNat_add, toNat_add_ofNat' (by omega)] at h2
      omega
  have hfpre : FinalizePre st.data := finalize_pre hpre g gr hk0 hs0 hrsp hrdi hrsi ⟨a, hha⟩
  refine call_then hpc1 hfinal hfpre fun st' hpc' hrspR hpost => ?_
  obtain ⟨hout, hsame2, hsv⟩ := hpost
  have hrR : ∀ p, (InRange (reg st.data .rdi) 32 p ∨
      InRange (stackBelow st.data finalizeStack) finalizeStack p) → Stk m0 p ∧ ¬InvSlot m0 p :=
    callee_R_ok g hrsp (n' := finalizeStack) (by decide) (a := reg st.data .rdi) (len := 32)
      (lo := 128) (by rw [hrdi, hh1]) (by omega) (by omega)
  have hoff : b5Offset + b5.length = b6Offset := by decide +kernel
  refine Eventually.done _ ⟨?_, ?_, ?_⟩
  · rw [hpc']; simp [hoff, Nat.add_assoc]
  · refine Inv.call g hinv hWr hrR hsame1 hkst hsame2 hsv ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hrspR]; exact congrArg (· + 8#64) hrsp
    · exact (hm1.regs .rbp (.ptr 0 200) rfl).trans hinv.rbp.symm
    · exact hm1.regs .r14 (.reg .r14) rfl
    · exact hm1.regs .r15 (.reg .r15) rfl
    · exact (hm1.regs .r13 (.reg .r13) rfl).trans hinv.r13
    · exact hm1.regs .rbx (.reg .rbx) rfl
    · exact hm1.regs .r12 (.reg .r12) rfl
  · have hfin := Keccak.finalize_eq hmid.hold
    have hha' : Keccak.finalize (bytesOf st.data.dmem (reg st.data .rsi) 344) = Keccak.hashBytes a := by
      rw [hrsi]; exact Keccak.finalize_eq hha
    rw [hha', hrdi] at hout
    exact hout

/-- **`b6`**: the digest's first 18 bytes become the running value; the path advances and the
counter is tested. -/
theorem b6_spec (hp : Placed code k) {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat}
    {cur D : List UInt8} (hz : z < nOf m0) (hinv : Inv m0 z (z + 1) cur m) (hD : D.length = 32)
    (hfin : BytesAt m.dmem (fr m0 + 128#64) D) :
    Eventually (step1 Host.exe)
      (fun st => ((z + 1 < nOf m0 ∧ st.pc = Host.addrOf (k + label_1Offset)) ∨
        (z + 1 = nOf m0 ∧ st.pc = Host.addrOf (k + b7Offset))) ∧
        Inv m0 (z + 1) (z + 1) (D.take 18) st.data)
      ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  have hk := hinv.kept
  have hmapF : Mapped m.dmem (fr m0) 600 := fun i hi => hk _ (mapped_frame hpre i hi)
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  let env : Env := Env.ofMachine m [(fr m0, 600)] (fun _ => 0)
    (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env midS m := by
    refine match_ofMachine (m := m) (regions := [(fr m0, 600)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec) (sregions := [600])
      (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨hinv.rsp, hinv.rbp, trivial⟩ trivial trivial trivial
  refine exec_then (hb6 hp) run_b6 hwf nofun hm fun st hm1 hpc1 => ?_
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hmem : env.mem0 = m.dmem := rfl
  have hbase0 : env.base 0 = fr m0 := rfl
  have hzone : ∀ w ∈ (after b6 midS).mem, w.r = 0 ∧ 24 ≤ w.off ∧ w.off + w.n ≤ 42 := b6_zone
  have hwri : ∀ p, Written env (after b6 midS) p →
      (fr m0).toNat + 24 ≤ p.toNat ∧ p.toNat < (fr m0).toNat + 42 := by
    intro p hw
    obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => 24 ≤ o ∧ o + n ≤ 42) hzone hw
    omega
  rw [after_eq run_b6] at hwri
  have hsame1 := hm1.sameOutside hwf
  have hkst : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hs0 : SameOutside m0.dmem st.data.dmem (Stk m0) := fun p hp => by
    rw [hsame1 p fun h => hp (by
      have := hwri p h
      rw [stk_iff g]; have := g.s; omega)]
    exact hinv.same p hp
  have hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 600 →
      (∀ i < n, findWrite 0 (o + i) (after b6 midS).mem = some (v, i)) →
      BytesAt st.data.dmem (fr m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
    fun hle hw => by
      rw [after_eq run_b6] at hw
      exact hm1.bytesAt_write hb0r hle hw
  have Fb : bytesOf m.dmem (fr m0 + 128#64) 32 = D := by
    have := bytesOf_of_bytesAt hfin
    rwa [hD] at this
  have l0 : (List.range 8).map (byteOf (env.load 0 128 8)) = (D.drop 0).take 8 := by
    rw [map_byteOf_load' env (by decide), hmem, hbase0]
    exact slice_eq Fb (addr_eq (a := fr m0) (c := 128) (d := 0) (e := 128) (by decide)) (by omega)
  have l8 : (List.range 8).map (byteOf (env.load 0 136 8)) = (D.drop 8).take 8 := by
    rw [map_byteOf_load' env (by decide), hmem, hbase0]
    exact slice_eq Fb (addr_eq (a := fr m0) (c := 128) (d := 8) (e := 136) (by decide)) (by omega)
  have l16 : (List.range 2).map (byteOf (env.load 0 144 2)) = (D.drop 16).take 2 := by
    rw [map_byteOf_load' env (by decide), hmem, hbase0]
    exact slice_eq Fb (addr_eq (a := fr m0) (c := 128) (d := 16) (e := 144) (by decide)) (by omega)
  have q24 := hwrite (o := 24) (n := 8) (v := .load 0 128 8) (by decide) b6_c24
  have q32 := hwrite (o := 32) (n := 8) (v := .load 0 136 8) (by decide) b6_c32
  have q40 := hwrite (o := 40) (n := 2) (v := tz16 (.load 0 144 2)) (by decide) b6_c40
  have tk : ∀ {c t : Nat}, c + t ≤ 18 → ((D.take 18).drop c).take t = (D.drop c).take t := by
    intro c t h
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  have hD18 : (D.take 18).length = 18 := by simp [hD]
  rw [show (List.range 8).map (byteOf (Sym.eval env (.load 0 128 8))) = ((D.take 18).drop 0).take 8 from
    by rw [tk (by omega)]; exact l0] at q24
  rw [show (List.range 8).map (byteOf (Sym.eval env (.load 0 136 8))) = ((D.take 18).drop 8).take 8 from
    by rw [tk (by omega)]; exact l8] at q32
  have t40 : (List.range 2).map (byteOf (Sym.eval env (tz16 (.load 0 144 2)))) =
      ((D.take 18).drop 16).take 2 := by
    rw [tk (by omega), ← l16]
    apply List.map_congr_left
    intro t ht
    exact byteOf_tz16 _ (List.mem_range.mp ht)
  rw [t40] at q40
  have hcur := bytesAt_three hD18 q24 q32 (addr_eq (a := fr m0) (c := 24) (d := 8) (e := 32) (by decide))
    q40 (addr_eq (a := fr m0) (c := 24) (d := 16) (e := 40) (by decide))
  have hn : env.load 0 80 8 = reg m0 .r9 :=
    load_of_wordAt (by rw [hbase0, hmem]; exact hinv.nP)
  have hnLe := g.nLe
  have hnW : (reg m0 .r9).toNat = nOf m0 := rfl
  have hoff : b6Offset + b6.length = b7Offset := by decide +kernel
  have hc : (SBool.not (SBool.cmp CmpOp.eq Width.W64 (Sym.load 0 80 8) (Sym.reg Reg64.r13))).eval env =
      !(reg m0 .r9 == BitVec.ofNat 64 (z + 1)) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hn]
    rw [show env.regs .r13 = reg m .r13 from rfl, hinv.r13]
  simp only [PcOk] at hpc1
  have hpcs : ((z + 1 < nOf m0 ∧ st.pc = Host.addrOf (k + label_1Offset)) ∨
      (z + 1 = nOf m0 ∧ st.pc = Host.addrOf (k + b7Offset))) := by
    by_cases h : nOf m0 = z + 1
    · right
      have he : reg m0 .r9 = BitVec.ofNat 64 (z + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), hnW, h]
      rw [hc, he, beq_self_eq_true] at hpc1
      refine ⟨h.symm, ?_⟩
      rw [hpc1]; simp [hoff, Nat.add_assoc]
    · left
      have hne : (reg m0 .r9 == BitVec.ofNat 64 (z + 1)) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        rw [toNat_ofNat_lt (by omega), hnW] at this
        exact h this
      rw [hc, hne] at hpc1
      refine ⟨by omega, ?_⟩
      rw [hpc1]; simp [lbl_1 hp]
  refine Eventually.done _ ⟨hpcs, ?_⟩
  refine Inv.mono2 g hinv ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs0 (fun p hp => hkst p (hinv.kept p hp)) ?_ hcur hD18
  · exact hm1.regs .rsp (.ptr 0 8) rfl |>.trans hinv.rsp.symm |>.trans rfl
  · exact (hm1.regs .rbp (.ptr 0 200) rfl).trans hinv.rbp.symm
  · exact hm1.regs .r14 (.reg .r14) rfl
  · refine (hm1.regs .r15 (.bin .add .W64 (.lit 18) (.reg .r15)) rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18) (env.regs .r15) = _
    rw [show env.regs .r15 = reg m .r15 from rfl, hinv.r15, add18]
  · exact (hm1.regs .r13 (.reg .r13) rfl).trans hinv.r13
  · exact hm1.regs .rbx (.reg .rbx) rfl
  · exact hm1.regs .r12 (.reg .r12) rfl
  · intro p hp hn'
    exact hsame1 p fun hw => hn' (hwri p hw)

end

end NativeRustcX64.TreeFold
