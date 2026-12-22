module

public import NativeRustcArm.WotsLeaf.Leaf2

/-!
# The leaf's updates: `PK.seed`, the address, the ends (`b37` to `b39`)

`LH m0 m E a`: the state between the leaf's calls: `LF`, X19 one, the address at `F + 1896`, the
ends at `F + 184`, the hasher at `F + 984` holding `a`. `upd_pre` and `upd_post` are
`Hasher::update`'s precondition and what it keeps at `F + 984`; `stage37`, `stage38` and `stage39` absorb `PK.seed`, the address and the ends.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

section
variable [Labels]

/-- Between the leaf's calls. -/
structure LH (m0 m : MachineData) (E a : List UInt8) : Prop where
  lf : LF m0 m
  elen : E.length = 800
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1
  adrs : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1896) ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0)
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 184) E
  holds : Keccak.HasherHolds (bytesOf m.dmem (frA m0 + BitVec.ofNat 64 984) 344) a

/-- `Hasher::update`'s precondition at `F + 984`, in a state of `LF`. -/
theorem upd_pre {m0 m : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m)
    (hh : ∃ a, Keccak.HasherHolds (bytesOf m.dmem (frA m0 + BitVec.ofNat 64 984) 344) a)
    {d : BitVec 64} {n : Nat}
    (hx0 : m.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 984) (hx1 : m.regs.X1.toBitVec = d)
    (hx2 : m.regs.X2.toNat = n) (hmd : Mapped m.dmem d n) (hnd : NoWrap d n)
    (hdh : Apart (frA m0 + BitVec.ofNat 64 984) 344 d n)
    (hds : Apart d n (stackBelow m updateStack) updateStack) : UpdatePre m := by
  have hN : updateStack ≤ 592 := by native_decide
  refine ⟨stackOk_lf hpre hL hN, rcAt_lf hpre hL hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∃ a, Keccak.HasherHolds (bytesOf m.dmem m.regs.X0.toBitVec 344) a
    rw [hx0]; exact hh
  · show Mapped m.dmem m.regs.X0.toBitVec 344
    rw [hx0]; exact fr_mapped hpre hL.kept (by omega)
  · show NoWrap m.regs.X0.toBitVec 344
    rw [hx0]; exact fr_nw hpre (by omega)
  · show Mapped m.dmem m.regs.X1.toBitVec m.regs.X2.toNat
    rw [hx1, hx2]; exact hmd
  · show NoWrap m.regs.X1.toBitVec m.regs.X2.toNat
    rw [hx1, hx2]; exact hnd
  · show Apart m.regs.X0.toBitVec 344 m.regs.X1.toBitVec m.regs.X2.toNat
    rw [hx0, hx1, hx2]; exact hdh
  · show Apart m.regs.X0.toBitVec 344 (stackBelow m updateStack) updateStack
    rw [hx0]; exact fr_below hpre hL.sp (by omega) hN
  · show Apart m.regs.X1.toBitVec m.regs.X2.toNat (stackBelow m updateStack) updateStack
    rw [hx1, hx2]; exact hds
  · show Apart m.regs.X0.toBitVec 344 rcAddr 192
    rw [hx0]; exact fr_rc hpre (by omega)

/-- What `Hasher::update` leaves at `F + 984`, and the bytes it keeps. -/
theorem upd_post {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m) {d : BitVec 64}
    {n : Nat} (hx0 : m.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 984) (hx1 : m.regs.X1.toBitVec = d)
    (hx2 : m.regs.X2.toNat = n) (hpost : UpdatePost m m') :
    LF m0 m' ∧ (∀ a, Keccak.HasherHolds (bytesOf m.dmem (frA m0 + BitVec.ofNat 64 984) 344) a →
      Keccak.HasherHolds (bytesOf m'.dmem (frA m0 + BitVec.ofNat 64 984) 344) (a ++ bytesOf m.dmem d n)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (frA m0 + BitVec.ofNat 64 984) 344 p ∨
      InRange (frA m0 - BitVec.ofNat 64 256) 256 p) ∧ Saved m m' := by
  obtain ⟨-, hholds, hsame, hsaved⟩ := hpost
  have hsb : stackBelow m updateStack = frA m0 - BitVec.ofNat 64 256 := by
    rw [stackBelow, hL.sp]; rfl
  have hso : SameOutside m.dmem m'.dmem (fun p ↦ InRange (frA m0 + BitVec.ofNat 64 984) 344 p ∨
      InRange (frA m0 - BitVec.ofNat 64 256) 256 p) := by
    have := hsame
    rw [hx0, hsb] at this
    exact this
  refine ⟨LF.of_call hpre hL hsaved (by omega) (by omega) (by omega) hso, ?_, hso, hsaved⟩
  intro a ha
  have := hholds a (by rw [hx0] at *; exact ha)
  rw [hx0, hx1, hx2] at this
  exact this

end

section
variable [Host] {k : Nat}

/-- **An update call** of the leaf: the block `ds` (a call of `Hasher::update(F + 984, d, n)`) and
the call, from a state between the leaf's calls: the hasher absorbs the `n` bytes at `d`. -/
theorem upd_stage (hc : Callees) {m0 m : MachineData} {E a : List UInt8} (hpre : WotsLeafPre m0)
    (hH : LH m0 m E a) {ds : List Directive} {off nxt : Nat} (hb : ds.IsInfixAt Host.prog (k + off))
    (hnxt : off + ds.length = nxt) {S : SState}
    (hrun : exec ds sFr = some (S, .call "_RNvMCsndc0WgnAaH_9keccak256NtB2_6Hasher6update"))
    (hS : regsOk S = true) (hmem : S.mem = []) (h19 : S.reg .X19 = some (.reg .X19))
    (hr0 : S.reg .X0 = some (.ptr 0 984)) {n : Nat} (hr2 : S.reg .X2 = some (.lit n)) {d : BitVec 64}
    (hr1 : ∀ m', Match (Env.ofMachine m (regsF m0)) S m' → m'.regs.X1.toBitVec = d)
    (hmd : Mapped m.dmem d n) (hnd : NoWrap d n)
    (hdh : Apart (frA m0 + BitVec.ofNat 64 984) 344 d n)
    (hds : Apart d n (stackBelow m updateStack) updateStack)
    (hd1 : n < 2 ^ 64) {bs : List UInt8} (hbs : bytesOf m.dmem d n = bs) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + nxt) ∧
      LH m0 st.data E (a ++ bs)) ⟨m, Host.addrOf (k + off)⟩ := by
  have g := geo_of hpre
  have hL := hH.lf
  have hwf := wfF hpre hL.kept
  refine exec_then hb hrun hwf (matchF hpre hL.sp hL.x26) fun st1 hm1 hpc => ?_
  have hd : st1.data.dmem = m.dmem := hm1.dmem_eq hwf hmem
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 984 := evPtr hm1 hr0
  have hx1 : st1.data.regs.X1.toBitVec = d := hr1 _ hm1
  have hx2 : st1.data.regs.X2.toNat = n := by
    have := congrArg BitVec.toNat (evLit hm1 hr2)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd1] at this
    exact this
  have hL1 : LF m0 st1.data := LF.of_block hpre hL hm1 hS (by rw [hmem]; intro w hw; cases hw)
  have hx19 : (st1.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1 :=
    (hm1.regs .X19 _ h19).trans hH.x19
  have hsb : stackBelow st1.data updateStack = stackBelow m updateStack := by
    rw [stackBelow, stackBelow, hL1.sp, hL.sp]
  have hh : ∃ a', Keccak.HasherHolds (bytesOf st1.data.dmem (frA m0 + BitVec.ofNat 64 984) 344) a' :=
    ⟨a, by rw [hd]; exact hH.holds⟩
  refine call_then hpc hc.2.2.1 (upd_pre hpre hL1 hh hx0 hx1 hx2 (by rw [hd]; exact hmd) hnd hdh
    (by rw [hsb]; exact hds)) fun st2 hpc2 hpost => ?_
  obtain ⟨hL2, hholds, hso, hsaved⟩ := upd_post hpre hL1 hx0 hx1 hx2 hpost
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hF : (frA m0).toNat + 2336 ≤ 2 ^ 64 := by omega
  have hAl : ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0).length = 22 := by
    simp [Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]
  have hA : BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 1896)
      ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0) := by rw [hd]; exact hH.adrs
  have hEn : BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 184) E := by rw [hd]; exact hH.ends
  refine .done _ ⟨?_, hL2, hH.elen, ?_, ?_, ?_, ?_⟩
  · rw [hpc2, ← hnxt, Nat.add_assoc]
  · rw [hsaved.1 .X19 rfl]; exact hx19
  · exact keep_frame hF (k := 256) (o := 984) (n := 344) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hso hA
  · exact keep_frame hF (k := 256) (o := 984) (n := 344) (by omega) (by omega)
      (by have := hH.elen; omega) (Or.inl (by have := hH.elen; omega)) hso hEn
  · have := hholds a (by rw [hd]; exact hH.holds)
    rw [hd, hbs] at this
    exact this

/-- **`b37`**: the hasher absorbs `PK.seed`. -/
theorem stage37 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E : List UInt8}
    (hpre : WotsLeafPre m0) (hH : LH m0 m E []) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b38Offset) ∧
      LH m0 st.data E ([] ++ bytesOf m0.dmem (seedA m0) 20)) ⟨m, Host.addrOf (k + b37Offset)⟩ := by
  have g := geo_of hpre
  have e := after_eq run_b37
  obtain ⟨r0, r1, r2, hmem, -⟩ := b37_regs
  have hS := regsOk_all.2.2.1
  have h19 := x19_all.2.1
  rw [e] at r0 r1 r2 hmem hS h19
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e1 : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have h832 := fr_toNat g (c := 984) (by omega)
  refine upd_stage hc hpre hH (hb37 hp) b37_next run_b37 hS hmem h19 r0 r2 (d := seedA m0)
    (fun m' hm ↦ (hm.regs .X1 _ r1).trans hH.lf.x20)
    (fun i hi ↦ hH.lf.kept _ (hpre.2.2.2.2.1 i hi)) hpre.2.2.2.2.2.1 ?_ ?_ (by native_decide) ?_
  · unfold Apart
    rw [h832]
    have := g.ps
    have hq : (seedA m0).toNat = m0.regs.X1.toBitVec.toNat := rfl
    omega
  · unfold Apart
    rw [sbN g hH.lf.sp (by native_decide)]
    have := g.ps
    have hq : (seedA m0).toNat = m0.regs.X1.toBitVec.toNat := rfl
    have hu : updateStack = 256 := rfl
    rw [hu]
    omega
  · apply bytesOf_congr
    intro i hi
    exact hH.lf.same _ (not_chg (a := seedA m0) (n := 20) g g.p g.op g.ps hi)

/-- **`b38`**: the hasher absorbs the address. -/
theorem stage38 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E a : List UInt8}
    (hpre : WotsLeafPre m0) (hH : LH m0 m E a) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b39Offset) ∧
      LH m0 st.data E (a ++ (keyOfMem m0.dmem (keyA m0)).adrs 1 0 0)) ⟨m, Host.addrOf (k + b38Offset)⟩ := by
  have g := geo_of hpre
  have e := after_eq run_b38
  obtain ⟨r0, r1, r2, hmem, -⟩ := b38_regs
  have hS := regsOk_all.2.2.2.1
  have h19 := x19_all.2.2.1
  rw [e] at r0 r1 r2 hmem hS h19
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e1 : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have h832 := fr_toNat g (c := 984) (by omega)
  have h1592 := fr_toNat g (c := 1896) (by omega)
  have hAl : ((keyOfMem m0.dmem (keyA m0)).adrs 1 0 0).length = 22 := by
    simp [Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]
  refine upd_stage hc hpre hH (hb38 hp) b38_next run_b38 hS hmem h19 r0 r2
    (d := frA m0 + BitVec.ofNat 64 1896) (fun m' hm ↦ evPtr hm r1)
    (fr_mapped hpre hH.lf.kept (by omega)) (fr_nw hpre (by omega)) ?_
    (fr_below hpre hH.lf.sp (by omega) (by native_decide)) (by native_decide) (bytesOf_eq' hH.adrs hAl)
  unfold Apart
  rw [h832, h1592]
  omega

/-- **`b37`**: the hasher absorbs the ends. -/
theorem stage39 (hp : Placed code k) (hc : Callees) {m0 m : MachineData} {E a : List UInt8}
    (hpre : WotsLeafPre m0) (hH : LH m0 m E a) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b40Offset) ∧
      LH m0 st.data E (a ++ E)) ⟨m, Host.addrOf (k + b39Offset)⟩ := by
  have g := geo_of hpre
  have e := after_eq run_b39
  obtain ⟨r0, r1, r2, hmem, -⟩ := b39_regs
  have hS := regsOk_all.2.2.2.2.1
  have h19 := x19_all.2.2.2.1
  rw [e] at r0 r1 r2 hmem hS h19
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e1 : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have h832 := fr_toNat g (c := 984) (by omega)
  have h504 := fr_toNat g (c := 184) (by omega)
  have hel := hH.elen
  refine upd_stage hc hpre hH (hb39 hp) b39_next run_b39 hS hmem h19 r0 r2
    (d := frA m0 + BitVec.ofNat 64 184) (fun m' hm ↦ evPtr hm r1)
    (fr_mapped hpre hH.lf.kept (by omega)) (fr_nw hpre (by omega)) ?_
    (fr_below hpre hH.lf.sp (by omega) (by native_decide)) (by native_decide) (bytesOf_eq' hH.ends hel)
  unfold Apart
  rw [h832, h504]
  omega

end

end

end NativeRustcArm.WotsLeaf
