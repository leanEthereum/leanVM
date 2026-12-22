module

public import NativeRustcVmArm.Bus.BytecodeShare.Check

namespace NativeRustcVmArm.Bus.BytecodeShare

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.BytecodeShare
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr

public section
open NativeRustcVm (EWAt WordAt)

/-- **A word a block copied**: region `rd`'s eight bytes at `od` are region `rs`'s at `os`. -/
theorem copied_word [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') {rd rr od os : Nat} {bd bs : BitVec 64}
    {szd szs : Nat} (hbd : rs[rd]? = some (bd, szd)) (hbs : rs[rr]? = some (bs, szs))
    (hd : od + 8 ≤ szd) (hmap : NativeRustcVm.Mapped m.dmem (bs + BitVec.ofNat 64 os) 8)
    (hw : ∀ i < 8, findWrite rd (od + i) S.mem = some (.load rr os 8, i)) :
    ∀ i < 8, m'.dmem.get? (bd + BitVec.ofNat 64 (od + i)) =
      m.dmem.get? (bs + BitVec.ofNat 64 (os + i)) := by
  have h1 := Bus.wordAt_write hm hbd hd hw
  have he : (Sym.load rr os 8).eval (Env.ofMachine m rs) =
      (NativeRustcVm.wordOf m.dmem (bs + BitVec.ofNat 64 os)).toBitVec := by
    show (Env.ofMachine m rs).load rr os 8 = _
    rw [load_eq_wordOf, Env.base_ofMachine m rs _ hbs]
    rfl
  rw [he, UInt64.ofBitVec_toBitVec] at h1
  have h2 := NativeRustcVm.wordAt_of_mapped hmap
  intro i hi
  have hi' : i < (NativeRustcVm.wordBytes (NativeRustcVm.wordOf m.dmem
      (bs + BitVec.ofNat 64 os))).length := by rw [NativeRustcVm.length_wordBytes]; exact hi
  rw [← NativeRustcVm.addr_add_add, ← NativeRustcVm.addr_add_add, h1 i hi', h2 i hi']

/-- Bytes moved from `a` to `b` carry the elements there. -/
theorem ewsAt_transfer {d d' : Mem 64} {a b : BitVec 64} {xs : List EW}
    (htr : ∀ i < 24 * xs.length, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (h : NativeRustcVm.EWsAt d a xs) : NativeRustcVm.EWsAt d' b xs := fun i hi ↦ by
  have := hi
  rw [NativeRustcVm.length_ewsBytes] at this
  rw [htr i this]
  exact h i hi

/-- An address inside `n` bytes from `a` that do not wrap. -/
theorem toNat_in {a : BitVec 64} {n o : Nat} (h : NoWrap a n) (ho : o < n) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
  NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at h; omega)

theorem kept_trans {d1 d2 d3 : DataMem} (h1 : Kept d1 d2) (h2 : Kept d2 d3) : Kept d1 d3 :=
  fun p hp ↦ h2 p (h1 p hp)

/-- The precondition's address facts the copy uses. -/
structure Addr (m0 : MachineData) : Prop where
  len : m0.regs.X4.toNat ≤ 63
  pnw : NoWrap m0.regs.X5.toBitVec ptBytes
  bnw : NoWrap m0.regs.X3.toBitVec (24 * m0.regs.X4.toNat)
  onw : NoWrap m0.regs.X0.toBitVec 64
  pst : Apart m0.regs.X5.toBitVec ptBytes (stackBelow m0 bytecodeShareStack) bytecodeShareStack
  bst : Apart m0.regs.X3.toBitVec (24 * m0.regs.X4.toNat) (stackBelow m0 bytecodeShareStack)
    bytecodeShareStack
  ost : Apart m0.regs.X0.toBitVec 64 (stackBelow m0 bytecodeShareStack) bytecodeShareStack
  pb : Apart m0.regs.X5.toBitVec ptBytes m0.regs.X3.toBitVec (24 * m0.regs.X4.toNat)
  op : Apart m0.regs.X0.toBitVec 64 m0.regs.X5.toBitVec ptBytes
  bt : Apart m0.regs.X3.toBitVec (24 * m0.regs.X4.toNat) m0.regs.X1.toBitVec tstateBytes
  sp : bytecodeShareStack ≤ m0.regs.SP.toNat

theorem addr_of [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData}
    (h : BytecodeSharePre a s0 m0) : Addr m0 := by
  obtain ⟨hS, -, -, -, -, hlen, hbl, hoo, hpo, hop, hpb, -, hbt⟩ := pre_parts h
  exact ⟨hlen, hpo.2.1, hbl.1.2, hoo.2.1, hpo.2.2.2.2.1, hbl.2, hoo.2.2.2.2.1, hpb, hop, hbt,
    hS.2.1⟩

/-- A byte of `bytecode_low` is no output of the copy. -/
theorem b_not_outsP [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {m0 : MachineData}
    (h : BytecodeSharePre a s0 m0) :
    ∀ j < 24 * m0.regs.X4.toNat, ¬outsP m0 (m0.regs.X3.toBitVec + BitVec.ofNat 64 j) := by
  intro j hj ho
  have A := addr_of h
  have htok := (pre_parts h).2.2.1
  have hin : InRange m0.regs.X3.toBitVec (24 * m0.regs.X4.toNat)
      (m0.regs.X3.toBitVec + BitVec.ofNat 64 j) :=
    NativeRustcVm.inRange_add hj (by have := A.bnw; unfold NoWrap at this; omega)
  rcases ho with ho | ho
  · exact NativeRustcVm.Apart.not_inRange A.bt A.bnw htok.footprint.1.2 hin ho
  · exact NativeRustcVm.Apart.not_inRange A.pb.symm A.bnw A.pnw hin ho

/-- **Words a block copied**: region `rd`'s `8 nw` bytes at `od` are region `rr`'s at `os`. -/
theorem copy_words [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m rs) S m') {rd rr od os nw : Nat} {bd bs : BitVec 64}
    {szd szs : Nat} (hbd : rs[rd]? = some (bd, szd)) (hbs : rs[rr]? = some (bs, szs))
    (hd : od + 8 * nw ≤ szd) (hmap : NativeRustcVm.Mapped m.dmem (bs + BitVec.ofNat 64 os) (8 * nw))
    (hw : ∀ w < nw, ∀ i < 8, findWrite rd (od + 8 * w + i) S.mem =
      some (.load rr (os + 8 * w) 8, i)) :
    ∀ i < 8 * nw, m'.dmem.get? (bd + BitVec.ofNat 64 (od + i)) =
      m.dmem.get? (bs + BitVec.ofNat 64 (os + i)) := by
  intro i hi
  have hw8 : i / 8 < nw := by omega
  have e := copied_word hm (od := od + 8 * (i / 8)) (os := os + 8 * (i / 8)) hbd hbs (by omega)
    (fun j hj ↦ by
      have := hmap (8 * (i / 8) + j) (by omega)
      rw [NativeRustcVm.addr_add_add]
      rwa [NativeRustcVm.addr_add_add, ← Nat.add_assoc] at this) (hw _ hw8)
    (i % 8) (Nat.mod_lt _ (by omega))
  rw [show od + 8 * (i / 8) + i % 8 = od + i by omega,
    show os + 8 * (i / 8) + i % 8 = os + i by omega] at e
  exact e

/-- Where a block wrote: in a region other than the frame. -/
theorem written_out {env : Env} {S : SState} (hwf : env.WF)
    (hS : ∀ w ∈ S.mem, w.r ≠ 0 ∧ ∀ b sz, env.regions[w.r]? = some (b, sz) → w.off + w.n ≤ sz)
    {q : BitVec 64} (hq : Written env S q) :
    ∃ r b sz, r ≠ 0 ∧ env.regions[r]? = some (b, sz) ∧ InRange b sz q := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
  obtain ⟨hr, hle⟩ := hS w hw
  have := hle b sz hb
  exact ⟨w.r, b, sz, hr, hb, by rw [Sym.inRange_iff (hwf.noWrap _ _ _ hb)]; omega⟩

/-- The writes of a block in a three-region environment, in regions 1 and 2, inside the
outputs. -/
theorem writeOk3 {m : MachineData} {vars : Nat → BitVec 64} {F : Nat}
    {slots : List (Nat × XReg)} {outs : BitVec 64 → Prop} {b0 b1 b2 : BitVec 64} {n1 n2 : Nat}
    (hout1 : ∀ i < n1, outs (b1 + BitVec.ofNat 64 i))
    (hout2 : ∀ i < n2, outs (b2 + BitVec.ofNat 64 i)) {w : Write}
    (h : (w.r = 1 ∧ w.off + w.n ≤ n1) ∨ (w.r = 2 ∧ w.off + w.n ≤ n2)) :
    WriteOk (Env.ofMachine m [(b0, F), (b1, n1), (b2, n2)] vars) F slots outs w := by
  refine .inr ⟨by omega, fun b sz hb ↦ ?_⟩
  change [(b0, F), (b1, n1), (b2, n2)][w.r]? = some (b, sz) at hb
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0] at hb <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact ⟨h1, hout1⟩
  · exact ⟨h1, hout2⟩

/-- The writes of a three-region block, in regions 1 and 2. -/
theorem out3 {m : MachineData} {vars : Nat → BitVec 64} {F : Nat} {b0 b1 b2 : BitVec 64}
    {n1 n2 : Nat} {w : Write} (h : (w.r = 1 ∧ w.off + w.n ≤ n1) ∨ (w.r = 2 ∧ w.off + w.n ≤ n2)) :
    w.r ≠ 0 ∧ ∀ b sz, (Env.ofMachine m [(b0, F), (b1, n1), (b2, n2)] vars).regions[w.r]? =
      some (b, sz) → w.off + w.n ≤ sz := by
  refine ⟨by omega, fun b sz hb ↦ ?_⟩
  change [(b0, F), (b1, n1), (b2, n2)][w.r]? = some (b, sz) at hb
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0] at hb <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> exact h1

/-- What a three-region block, writing regions 1 and 2, changed. -/
theorem same3 [Kraken.Labels] {m m' : MachineData} {b0 b1 b2 : BitVec 64} {F n1 n2 : Nat}
    {S : SState} (hm : Match (Env.ofMachine m [(b0, F), (b1, n1), (b2, n2)]) S m')
    (hwf : (Env.ofMachine m [(b0, F), (b1, n1), (b2, n2)]).WF)
    (h : ∀ w ∈ S.mem, (w.r = 1 ∧ w.off + w.n ≤ n1) ∨ (w.r = 2 ∧ w.off + w.n ≤ n2)) :
    SameOutside m.dmem m'.dmem (fun q ↦ InRange b1 n1 q ∨ InRange b2 n2 q) :=
  NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun q hq ↦ by
    obtain ⟨r, b, sz, hr, hb, hin⟩ := written_out hwf (fun w hw ↦ out3 (h w hw)) hq
    change [(b0, F), (b1, n1), (b2, n2)][r]? = some (b, sz) at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl hin
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr hin
    | r + 3, hb => simp at hb

/-- `n` bytes inside `N` bytes from `a`. -/
theorem sub_range {d : DataMem} {a : BitVec 64} {N o n : Nat} (hm : NativeRustcVm.Mapped d a N)
    (hnw : NoWrap a N) (hon : o + n ≤ N) :
    NativeRustcVm.Mapped d (a + BitVec.ofNat 64 o) n ∧ NoWrap (a + BitVec.ofNat 64 o) n ∧
      (o < N → (a + BitVec.ofNat 64 o).toNat = a.toNat + o) := by
  refine ⟨fun i hi ↦ by rw [NativeRustcVm.addr_add_add]; exact hm _ (by omega), ?_,
    fun ho ↦ toNat_in hnw ho⟩
  unfold NoWrap at hnw ⊢
  rcases Nat.lt_or_ge o N with ho | ho
  · rw [toNat_in hnw ho]; omega
  · have : n = 0 := by omega
    subst this
    have := (a + BitVec.ofNat 64 o).isLt
    omega

theorem toUInt64_add4 (x : UInt64) : (x.toNat + 4).toUInt64 = x + 4 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  have : (4 : UInt64).toNat = 4 := rfl
  omega

abbrev tailAddr (m0 : MachineData) :=
  m0.regs.X5.toBitVec + BitVec.ofNat 64 (24 * m0.regs.X4.toNat)

structure Cp (m0 m : MachineData) (j : Nat) (st : MachineData) : Prop where
  fr : Fr m0 672 bytecodeShareStack slots keep (outsP m0) st
  x19 : st.regs.getXReg .X19 = m0.regs.X0
  x25 : (st.regs.getXReg .X25).toBitVec = loc m0 24
  x8 : st.regs.getXReg .X8 = m0.regs.X4 + 4
  x9 : (st.regs.getXReg .X9).toBitVec = tailAddr m0
  cpy : ∀ i < 24 * j, st.dmem.get? (m0.regs.X5.toBitVec + BitVec.ofNat 64 i) =
    m0.dmem.get? (m0.regs.X3.toBitVec + BitVec.ofNat 64 i)
  same : SameOutside m.dmem st.dmem (InRange m0.regs.X5.toBitVec ptBytes)
  kept : Kept m.dmem st.dmem

variable [Host] {a : NativeRustcVm.Region} {s0 s3 : TState} {m0 m : MachineData} {k : Nat} {sh v : EW} {sp : Array EW}

private theorem matchEnd {st : MachineData} (hS : StackOk m0 bytecodeShareStack)
    (hsp : st.regs.SP.toBitVec = base m0 672) (h19 : st.regs.getXReg .X19 = m0.regs.X0)
    (h9 : (st.regs.getXReg .X9).toBitVec = tailAddr m0)
    (h25 : (st.regs.getXReg .X25).toBitVec = loc m0 24) :
    Match (Env.ofMachine st [(base m0 672, 672), (m0.regs.X0.toBitVec, 64), (tailAddr m0, 96)]) frEnd st :=
  match_ofMachine (sregions := [(672, true), (64, false), (96, false)])
    (regions := [(base m0 672, 672), (m0.regs.X0.toBitVec, 64), (tailAddr m0, 96)])
    ⟨rfl, fun _ ↦ Bus.base_aligned hS N_ge rfl, rfl, nofun, rfl, nofun, trivial⟩
    (by simp [Sym.eval, Env.base_ofMachine_eq, hsp])
    ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using congrArg UInt64.toBitVec h19,
      by simpa [Sym.eval, Env.base_ofMachine_eq] using h9,
      by simpa [Sym.eval, Env.base_ofMachine_eq] using h25, trivial⟩ trivial trivial trivial

/-- **`b17` and the epilogue**: the slot point after the copied elements, the result. -/
theorem finish (hp : Placed code k) (h : BytecodeSharePre a s0 m0) {st : MachineData}
    (hcp : Cp m0 m m0.regs.X4.toNat st)
    (hsp : NativeRustcVm.EWsAt m.dmem (loc m0 24) sp.toList)
    (hsh : NativeRustcVm.EWAt m.dmem (loc m0 0) sh)
    (hv : NativeRustcVm.EWAt m.dmem (loc m0 552) v)
    (hsz : sp.size = 4) (hts : TStateAt m.dmem m0.regs.X1.toBitVec a s3)
    (hr : res s0 m0 = some ((sh, slice m0 m0.regs.X3 m0.regs.X4 ++ sp, v), s3)) :
    Eventually (step1 Host.exe) (Goal a s0 m0) ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.BytecodeShare.b17Offset)⟩ := by
  obtain ⟨hS, -, hts0, -, -, -, hbl, hoo, hpo, -⟩ := pre_parts h
  have A := addr_of h
  have hlen := A.len
  have hN := A.sp
  have hpnw : m0.regs.X5.toBitVec.toNat + 1608 ≤ 2 ^ 64 := A.pnw
  have hpnwA : NoWrap m0.regs.X5.toBitVec 1608 := A.pnw
  have hTail : (m0.regs.X5.toBitVec + BitVec.ofNat 64 (24 * m0.regs.X4.toNat)).toNat = m0.regs.X5.toBitVec.toNat + 24 * m0.regs.X4.toNat := toNat_in hpnwA (by omega)
  obtain ⟨hmP, hnwP, -⟩ := sub_range (d := st.dmem) (o := 24 * m0.regs.X4.toNat) (n := 96)
    (fun i hi ↦ hcp.fr.kept _ (hpo.1 i hi)) hpnwA (by show _ ≤ 1608; omega)
  have hwf : (Env.ofMachine st [(base m0 672, 672), (m0.regs.X0.toBitVec, 64),
      (m0.regs.X5.toBitVec + BitVec.ofNat 64 (24 * m0.regs.X4.toNat), 96)]).WF :=
    wf_frame3 hS N_ge hcp.fr.kept (fun i hi ↦ hcp.fr.kept _ (hoo.1 i hi)) A.onw hmP hnwP A.ost
      (by have := A.pst; rw [ptBytes_eq] at this; unfold Apart at this ⊢; rw [hTail]; omega)
      (by have := A.op; rw [ptBytes_eq] at this; unfold Apart at this ⊢; rw [hTail]; omega)
  have hm := matchEnd hS hcp.fr.sp hcp.x19 hcp.x9 hcp.x25
  refine exec_then (b17_in_code.trans hp.1 (by simp [b17])) run_b17 hwf hm fun st' hm' hpc ↦ ?_
  have hW : ∀ w ∈ (after b17 frEnd).mem, (w.r = 1 ∧ w.off + w.n ≤ 64) ∨
      (w.r = 2 ∧ w.off + w.n ≤ 96) := by
    rw [Bus.after_eq run_b17]; decide
  rw [Bus.after_eq run_b17] at hW
  have hfr : Fr m0 672 bytecodeShareStack slots keep (outs m0) st'.data :=
    Fr.ofBlockW (Bus.Fr.mono hcp.fr outsP_all) hm hm' hwf rfl rfl (fun r hr ↦ absurd hr List.not_mem_nil)
      rfl N_ge hN slots_le fun w hw ↦ writeOk3
        (fun i hi ↦ .inl (NativeRustcVm.inRange_add hi (by have := A.onw; unfold NoWrap at this; omega)))
        (fun i hi ↦ .inr (.inr (by
          rw [NativeRustcVm.addr_add_add]
          exact NativeRustcVm.inRange_add (by unfold ptBytes sharePointSlots busPointCap; omega)
            (by unfold ptBytes sharePointSlots busPointCap; omega)))) (hW w hw)
  have hsEnd := same3 hm' hwf hW
  -- the output's words
  have w0 := Bus.wordAt_write hm' (r := 1) (o := 0) rfl (by omega) (v := .lit 1) (by decide)
  have keepEW {o : Nat} {e : EW} (ho : o + 24 ≤ 672) (he : EWAt m.dmem (loc m0 o) e) :
      EWAt st.dmem (loc m0 o) e := by
    refine NativeRustcVm.BytesAt.of_sameOutside he hcp.same fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [NativeRustcVm.addr_add_add] at hq
    exact frame_not_out (context h) hpo (NativeRustcVm.inRange_add (by omega) (by decide)) hq
  have ⟨s0w, s1w, s2w⟩ := loadLoc (keepEW (by decide) hsh)
  have ⟨v0w, v1w, v2w⟩ := loadLoc (keepEW (by decide) hv)
  have wr (o j : Nat) (hle : o + 8 ≤ 64)
      (hw : ∀ i < 8, findWrite 1 (o + i) (Bus.after b17 frEnd).mem = some (.load 0 j 8, i))
      (x : UInt64) (hx : (Sym.load 0 j 8).eval (Env.ofMachine st [(base m0 672, 672)]) = x.toBitVec) :
      WordAt st'.data.dmem (m0.regs.X0.toBitVec + BitVec.ofNat 64 o) x := by
    rw [Bus.after_eq run_b17] at hw
    have w := Bus.wordAt_write hm' rfl hle hw
    have e : (Sym.load 0 j 8).eval (Env.ofMachine st [(base m0 672, 672), (m0.regs.X0.toBitVec, 64),
        (tailAddr m0, 96)]) = x.toBitVec := by
      change Env.load _ 0 j 8 = _
      change Env.load (Env.ofMachine st [(base m0 672, 672)]) 0 j 8 = _ at hx
      rw [load_eq_wordOf] at hx ⊢
      exact hx
    simpa only [e, UInt64.ofBitVec_toBitVec] using w
  have w8 := wr 8 0 (by decide) (by decide) sh.c0 s0w
  have w16 := wr 16 8 (by decide) (by decide) sh.c1 s1w
  have w24 := wr 24 16 (by decide) (by decide) sh.c2 s2w
  have w32 := Bus.wordAt_write hm' (r := 1) (o := 32) rfl (by decide) (v := .reg .X8) (by decide)
  have w40 := wr 40 552 (by decide) (by decide) v.c0 v0w
  have w48 := wr 48 560 (by decide) (by decide) v.c1 v1w
  have w56 := wr 56 568 (by decide) (by decide) v.c2 v2w
  simp only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hcp.x8, NativeRustcVm.addr_add_zero] at w0 w32
  -- the slot point's copy
  have hcpy := copy_words hm' (rd := 2) (rr := 0) (od := 0) (os := 24) (nw := 12) rfl rfl
    (by omega) (fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact hcp.fr.kept _ ((Bus.frame_mapped hS N_ge).1 _ (by omega))) (by decide)
  have hblL : (slice m0 m0.regs.X3 m0.regs.X4).toList.length = m0.regs.X4.toNat := by simp [slice]
  have hk : Kept m.dmem st'.data.dmem := kept_trans hcp.kept (hm'.kept hwf)
  simp only [PcOk] at hpc
  refine at_pc (hpc.trans (hp.label (j := NativeRustcVmArm.Vm.BytecodeShare.b19Offset) NativeRustcVmArm.Vm.BytecodeShare.label_11_at)) (exit19 hp h hfr ⟨?_, fun x s' hx ↦ ?_⟩)
  · rw [hr]
    simp only [Option.map_some, OptShareAt, off]
    refine ⟨w0, NativeRustcVm.ewAt_iff.mpr ⟨w8, ?_, ?_⟩, ?_, NativeRustcVm.ewAt_iff.mpr ⟨w40, ?_, ?_⟩⟩
    · rw [NativeRustcVm.addr_add_add]; exact w16
    · rw [NativeRustcVm.addr_add_add]; exact w24
    · rw [Array.size_append, hsz, show (slice m0 m0.regs.X3 m0.regs.X4).size = m0.regs.X4.toNat by simp [slice], toUInt64_add4]
      exact w32
    · rw [NativeRustcVm.addr_add_add]; exact w48
    · rw [NativeRustcVm.addr_add_add]; exact w56
  · rw [hr] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · simp only [Array.toList_append]
      refine NativeRustcVm.ewsAt_append.mpr ⟨?_, ?_⟩
      · refine ewsAt_transfer (a := m0.regs.X3.toBitVec) (fun i hi ↦ ?_)
          (NativeRustcVm.ewsAt_of_mapped (d := m0.dmem) hbl.1.1)
        rw [hblL] at hi
        rw [hsEnd _ fun hq ↦ ?_, hcp.cpy i hi]
        beta_reduce at hq
        rw [Sym.inRange_iff A.onw, Sym.inRange_iff hnwP, hTail, toNat_in hpnwA (by omega)] at hq
        have := A.op
        rw [ptBytes_eq] at this
        unfold Apart at this
        omega
      · simp only [hblL]
        refine ewsAt_transfer (a := loc m0 24) (fun i hi ↦ ?_) hsp
        rw [Array.length_toList, hsz] at hi
        have e := hcpy i (by omega)
        rw [Nat.zero_add] at e
        rw [e, ← NativeRustcVm.addr_add_add]
        exact hcp.same _ (fun hq ↦ by
          rw [NativeRustcVm.addr_add_add] at hq
          exact frame_not_out (context h) hpo (NativeRustcVm.inRange_add (by omega) (by decide)) hq)
    · refine hts.frame (R := fun q ↦ InRange m0.regs.X5.toBitVec ptBytes q ∨ InRange m0.regs.X0.toBitVec 64 q) hk ?_ ?_
      · intro q hq
        rcases hq with hq | hq
        · exact ⟨NativeRustcVm.Apart.not_inRange hpo.2.2.1 hpo.2.1 hts0.footprint.1.2 hq,
            NativeRustcVm.Apart.not_inRange hpo.2.2.2.1 hpo.2.1 hts0.footprint.2.1.2 hq⟩
        · exact ⟨NativeRustcVm.Apart.not_inRange hoo.2.2.1 hoo.2.1 hts0.footprint.1.2 hq,
            NativeRustcVm.Apart.not_inRange hoo.2.2.2.1 hoo.2.1 hts0.footprint.2.1.2 hq⟩
      · intro q hq
        rw [hsEnd q fun h' ↦ hq ?_, hcp.same q (fun h' ↦ hq (.inl h'))]
        · rcases h' with h' | h'
          · exact .inr h'
          · left
            rw [Sym.inRange_iff hnwP, hTail] at h'
            rw [ptBytes_eq, Sym.inRange_iff hpnw]
            omega

end
end NativeRustcVmArm.Bus.BytecodeShare
