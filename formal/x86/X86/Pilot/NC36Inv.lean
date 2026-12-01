module

public import X86.Pilot.NC36Model
public import X86.Cfg.Tac2

/-!
# The claim blocks task: the cuts and the entry

`H18` is the claim head (claims `s..i` done), `Cur` claim `i`'s `gamma` back from `eq_part` in the frame, `F37` the
forward scan at entry `t` (the entries before it zero), `Bk` the backward scan at count `n` (the entries from `n` zero,
`first` in RCX) at directive 50 (the test) or 53 (the element). `w0` reaches the head or, for an empty range, returns.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- What every point keeps, claims `s..b` done. -/
structure Bs (m : MachineData) (b : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (R 80 m) (ws m) d
  done : Done m d.dmem b
  fr : SameOutside m.dmem d.dmem (XT m b)
  lv : ∀ a, (m.dmem.get? a).isSome → live d.dmem a = live m.dmem a

/-- The registers every point past the entry keeps, at claim `i`. -/
structure Rg (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = R 80 m + BitVec.ofNat 64 8
  rbx : reg d .rbx = reg m .rdx
  rbp : reg d .rbp = BitVec.ofNat 64 (nC m)
  r12 : reg d .r12 = outP m
  r13 : reg d .r13 = cP m
  r14 : reg d .r14 = BitVec.ofNat 64 i
  r15 : reg d .r15 = lvP m

/-- The claim head. -/
structure H18 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  si : sOf m ≤ i
  ie : i < eOf m
  rg : Rg m i st.data
  bs : Bs m i st.data

/-- Claim `i`'s `gamma` back from `eq_part`: `Vec { cap: c, ptr: p, len }` at 8 in the frame. -/
structure Cur (m : MachineData) (i : Nat) (p : BitVec 64) (c : Nat) (d : MachineData) : Prop where
  si : sOf m ≤ i
  ie : i < eOf m
  rg : Rg m i d
  bs : Bs m i d
  w8 : word d.dmem (R 80 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 c
  w16 : word d.dmem (R 80 m + BitVec.ofNat 64 16) = p
  w24 : word d.dmem (R 80 m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (G m)
  cl : G m ≤ c
  c63 : c * 16 < 2 ^ 63
  blk : Blk m d.dmem p (c * 16)
  tbl : TblAt d.dmem p (gam m i) (G m)
  ap : ∀ i', sOf m ≤ i' → i' < i → Apart (ptrS m d.dmem i') (capS m d.dmem i' * 16) p (c * 16)

/-- The forward scan at entry `t`. -/
structure F37 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  cur : Cur m i p c st.data
  tG : t < G m
  rdi : reg st.data .rdi = p + BitVec.ofNat 64 (16 * t)
  rcx : reg st.data .rcx = BitVec.ofNat 64 t
  rdx : reg st.data .rdx = p + BitVec.ofNat 64 (16 * G m)
  rax : reg st.data .rax = BitVec.ofNat 64 (16 * G m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (G m)
  z : ∀ j < t, gam m i j = (0, 0)

/-- The backward scan at count `n`, at directive `a`. -/
structure Bk (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (c n a : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + a)
  cur : Cur m i p c st.data
  nG : n ≤ G m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (firstNZ (gam m i) (G m))
  rdi : reg st.data .rdi = BitVec.ofNat 64 (i + 1)
  rax : reg st.data .rax = -BitVec.ofNat 64 (16 * n)
  rdx : reg st.data .rdx = p + BitVec.ofNat 64 (16 * n)
  rsi : reg st.data .rsi = BitVec.ofNat 64 n
  z : ∀ j, n ≤ j → j < G m → gam m i j = (0, 0)

omit [XHostV] [AllocModel] in
theorem G_pos (m : MachineData) : 1 ≤ G m := Nat.one_le_two_pow

theorem G_le {m : MachineData} (hpre : Pre m) : G m ≤ 2 ^ 57 :=
  Nat.pow_le_pow_right (by decide) (by have := hpre.l63; omega)

/-- The pushes' slots: inside the window, apart from the registry. -/
theorem push_xt {m : MachineData} (hpre : Pre m) {d : DataMem} (b : Nat)
    (hf : SameOutside m.dmem d (InRange (R 80 m + BitVec.ofNat 64 32) 48)) :
    SameOutside m.dmem d (XT m b) ∧ ∀ a, live d a = live m.dmem a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e32 : (R 80 m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 48 := by
    rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
    omega_only [g0]
  refine ⟨hf.mono fun a h => .inr (.inr (.inl (inW_sub hpre (by omega_only []) (by omega_only [e32, g0])
    (by omega_only [e32, g0]) h))), MallocKit.live_eq hf fun i hi h => ?_⟩
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at wG
  unfold NoWrap at b0
  rw [g1] at wG
  rw [inRange_iff (by omega_only [e32, g0, g3]), e32, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
  omega_only [h, wG, g0, hi]

/-- **The entry**: to the first claim's head, or the return for an empty range. -/
theorem toHead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H18 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre (d := m.dmem) fun _ h => h
  have aC := hpre.cl.w
  have aCR : Apart (R 80 m) 88 (clOf m) 40 := by
    unfold Apart at aC ⊢
    rw [g2]
    rw [g1] at aC
    omega
  let E := Env.ofMachine m [(R 80 m, 88), (clOf m, 40)] (fun _ => 0) (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hpre.cl.map, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aCR)
  have h0 : Match E (init [88, 40] [(.rsp, .ptr 0 80)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S0 m := h0.withAlias (by
    show m.regs.get64 .rdi = _
    rw [Env.base_eq (b := clOf m) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl)
  have hl : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cl.map ho
  have hse := hpre.se
  have hen := hpre.en
  have hs : E.regs .rsi = BitVec.ofNat 64 (sOf m) := ofNatTo _
  have he : E.regs .rdx = BitVec.ofNat 64 (eOf m) := ofNatTo _
  have hc : ∀ {b : Bool}, (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b h
    simp only [SBool.eval, Sym.eval] at h
    rw [hs, he, BasisEq.ult_ofNat (a := sOf m) (b := eOf m) (reg m .rsi).isLt (reg m .rdx).isLt] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
      o26 o27
    have hes : eOf m ≤ sOf m := (hc hc1.1).mp rfl
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m + BitVec.ofNat 64 32) 48) :=
      hm1.sameOutside_range hwf o10 (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl
        (hFn.mono (by decide)) (by decide)
    obtain ⟨hx, hlv⟩ := push_xt hpre (eOf m) hf1
    exact .done _ (.inr ⟨exit_ret (r := 0) rfl hFm (o := 80) (by decide) (by rw [r_add]) hpc1,
      exit_rsp hm1 rfl o3 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx, fun a _ => hlv a,
      hm1.calleeSaved o1, hm1.kept hwf, hm1.df⟩)
  · ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
      o26 o27
    have hlt : sOf m < eOf m := by
      have h := hc hc1.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m + BitVec.ofNat 64 32) 48) :=
      hm1.sameOutside_range hwf o26 (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl
        (hFn.mono (by decide)) (by decide)
    obtain ⟨hx, hlv⟩ := push_xt hpre (sOf m) hf1
    have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
        (loadSym w0.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [o27]; rfl) rfl ho
    have hcf : CallFrame m (R 80 m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hW1 32 (by decide)).trans (by rw [o20]; rfl)
      · exact (hW1 40 (by decide)).trans (by rw [o21]; rfl)
      · exact (hW1 48 (by decide)).trans (by rw [o22]; rfl)
      · exact (hW1 56 (by decide)).trans (by rw [o23]; rfl)
      · exact (hW1 64 (by decide)).trans (by rw [o24]; rfl)
      · exact (hW1 72 (by decide)).trans (by rw [o25]; rfl)
      · refine (hf1.word fun j hj h => ?_).trans (by rw [r_add])
        have e32 : (R 80 m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 48 := by
          rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
          omega_only [g0]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [e32, g0, g3]), e32,
          toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hj]), g2] at h
        omega_only [h, g0]
    have hbp : reg st1.data .rbp = BitVec.ofNat 64 (nC m) := by
      refine (hm1.regs .rbp _ o14).trans ?_
      have h16 : E.load 1 16 8 = BitVec.ofNat 64 (nC m) := (hl 16 (by decide)).trans (ofNatTo _)
      simp only [Sym.eval, SBool.eval, h16, hs, BasisEq.ult_ofNat (a := nC m) (b := sOf m) (cw m 16).isLt
        (reg m .rsi).isLt, BasisEq.eqNat (a := nC m) (b := sOf m) (cw m 16).isLt (reg m .rsi).isLt]
      split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        congr 1
        omega
      · rfl
    exact .done _ (.inl ⟨hpc1, Nat.le_refl _, hlt, ⟨(hm1.regs .rsp _ o15).trans (eval_ptr rfl 8),
      hm1.regs .rbx _ o13, hbp, (hm1.regs .r12 _ o16).trans (hl 32 (by decide)),
      (hm1.regs .r13 _ o17).trans (hl 8 (by decide)), (hm1.regs .r14 _ o18).trans hs,
      (hm1.regs .r15 _ o19).trans (hl 24 (by decide))⟩,
      ⟨hcf, ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx,
        fun a _ => hlv a⟩⟩)

end

end

end X86.Pilot.NC36Model
