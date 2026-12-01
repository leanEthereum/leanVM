module

public import X86.Auto.ARPInv
public import X86.Auto.ViewEntry
public import X86.Auto.VcL
public import X86.Auto.RulesHD
public import X86.Sym.Gf2
public meta import X86.Auto.ARPWalks
public meta import X86.Sym

/-!
# `add_round_poly`: the window, the entry
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0 Tr doneL fixOf geo)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- A byte of the erased set: in `self`'s last 232 bytes or the entry's block. -/
theorem inX (hc : RoundPoly.Pre m) {a : BitVec 64} (h : XB m a) :
    ((selfOf m).toNat + 24 ≤ a.toNat ∧ a.toNat < (selfOf m).toNat + 256) ∨
      (capM m ≠ 0 ∧ (ptrM m).toNat ≤ a.toNat ∧ a.toNat < (ptrM m).toNat + capM m * 16) := by
  rcases h with h | h
  · have hn := hc.sN
    unfold NoWrap at hn
    have e : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := RoundPoly.add_nat (by omega_only [hn])
    rw [inRange_iff (by rw [e]; omega_only [hn]), e] at h
    omega_only [h]
  · by_cases hcap : capM m = 0
    · unfold blkM blkAt at h
      have : capAt m.dmem (vOf m) = 0 := hcap
      simp only [this, ↓reduceIte] at h
      unfold InRange at h
      omega
    · obtain ⟨-, -, -, o4, -, -⟩ := hc.vec.own hcap
      unfold NoWrap at o4
      unfold blkM blkAt ptrM at h
      simp only [show capAt m.dmem (vOf m) ≠ 0 from hcap, ↓reduceIte] at h
      rw [inRange_iff o4] at h
      exact .inr ⟨hcap, h⟩

/-- The window and the frame hold no erased byte. -/
theorem winOut (hc : RoundPoly.Pre m) {a : BitVec 64} (h : InRange (W 648 m) (stack + 656) a) : ¬XB m a := by
  intro hx
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := geo hc
  rw [inRange_iff (by omega_only [w0])] at h
  rcases inX hc hx with h1 | ⟨hcap, h1, h2⟩
  · omega_only [h, h1, sW]
  · have := hc.bW hcap
    unfold Apart at this
    omega_only [h, h1, h2, this]

/-- The window below the frame, at the erased entry. -/
theorem allocWin (hc : RoundPoly.Pre m) : AllocWin (E0 m) 48 600 := by
  have hs := hc.stk
  have e : winBase (E0 m) 48 600 = W 648 m := winBase_eq m
  refine ⟨?_, ?_, ?_, ?_, hs.df⟩
  · show stack + 600 + 48 ≤ (rspOf m).toNat
    have := hs.sp
    omega_only [this]
  · rw [e]
    intro i hi
    rw [eraseM_out (winOut hc (DispatchKit.inRange_self hs.wNw (by omega_only [hi])))]
    exact hs.wMap i (by omega_only [hi])
  · rw [e]
    exact hs.wNw.mono (by omega)
  · rw [e]
    exact hs.wG.mono (by omega) (Nat.le_refl _)

omit [XHost] [AllocModel] in
theorem ev_shl4 [Labels] (env : Env) (x : Sym) (h : (x.eval env).toNat * 2 ^ 4 < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit 4)).eval env).toNat = (x.eval env).toNat * 2 ^ 4 := by
  rw [ev_bin, ev_lit, EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The heap ranges at the entry: the coefficients. -/
theorem heapAt (hv : PreV m) :
    heapOf heapE ((Cut2.entry 48 [] [] []).envAt k (entryG m 48 []) m) = [(xsP m, 16 * nOf m)] := by
  have hc := hv.toClassic
  have hn := hc.fit
  have e : Skel.substV named (.var 18) = Sym.bin .shl .W64 (.var 3) (.lit 4) := rfl
  have hb : (reg m .rdx).toNat * 2 ^ 4 < 2 ^ 64 := by
    unfold nOf at hn
    omega_only [hn]
  show [((Sym.var 4).eval _, ((Skel.substV named (.var 18)).eval _).toNat)] = _
  rw [e, ev_shl4 _ _ (by rw [ev_var, vars_envAt]; exact hb), ev_var, vars_envAt, ev_var, vars_envAt]
  simp only [List.cons.injEq, Prod.mk.injEq, and_true]
  exact ⟨rfl, by show (reg m .rdx).toNat * 2 ^ 4 = 16 * nOf m; unfold nOf; omega⟩

/-- **The entry as views**: the frame and the coefficients owned cells, the coefficients the heap range. -/
theorem entryA (hv : PreV m) : At2H k m 48 (OA m) cE (fun _ _ => True) (entryG m 48 []) ⟨m, Host.addrOf k⟩ := by
  have hc := hv.toClassic
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hvv, hB⟩ := geo hc
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have hS : Sep m.dmem (entryCells m 48 [] ++ [(xsP m, 16 * nOf m)]) [] := by
    refine Sep.toOwn (hv.sep.sub (own' := entryCells m 48 []) (ro' := [(xsP m, 16 * nOf m)]) (I := [0]) (J := [3])
      (by decide) (.cons ⟨_, rfl, ?_⟩ .nil) (.cons ⟨_, rfl, wi_refl _⟩ .nil) (by decide))
    show Within (rspOf m - BitVec.ofNat 64 48) 56 (W 648 m) (stack + 656)
    unfold Within
    omega_only [hF, hW, h0]
  refine At2H.entryH (rest := []) (ro := []) (H := [(xsP m, 16 * nOf m)]) (hs := heapE) hS (by simp) ?_ ?_
    (allocWin hc).onw
  · exact heapAt hv
  · have e17 : entryG m 48 [] 17 = rspOf m - BitVec.ofNat 64 48 := rfl
    intro c hc _ o ho
    simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [entryCells, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rcases ho with rfl | rfl <;> (unfold Apart; dsimp only)
    · rw [e17, hF]
      omega_only [hW, h0]
    · rw [e17, hF]
      omega_only [wG, hW, h0]
    · omega_only [xW]
    · omega_only [xG]

omit [XHost] [AllocModel] in
/-- `16 * (CL ^ 1)` as the binary computes it, for a byte `x` of `0` or `1`. -/
theorem fix_val [Labels] (x : BitVec 64) (h : x.toNat % 256 ≤ 1) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x
      (BinOp.apply .xor .W8 x (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * (if x.toNat % 256 = 0 then 1 else 0)) := by
  have e : (low .W8 x).toNat = x.toNat % 256 := by simp [low]
  have hb : low .W8 x = 0#8 ∨ low .W8 x = 1#8 := by
    by_cases h0 : x.toNat % 256 = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [e, h0]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [e]; show _ = 1; omega))
  simp only [BinOp.apply, UnOp.apply]
  rw [Gf2.low8_replaceLow]
  rcases hb with hb | hb
  · rw [show x.toNat % 256 = 0 by rw [← e, hb]; rfl]
    simp only [↓reduceIte]
    rw [show low .W8 x = 0#8 from hb]
    decide
  · rw [show x.toNat % 256 = 1 by rw [← e, hb]; rfl]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [show low .W8 x = 1#8 from hb]
    decide

omit [XHost] [AllocModel] in
theorem fixT_eval [Labels] {E : Env} (h : (E.vars 2).toNat % 256 ≤ 1) :
    fixT.eval E = BitVec.ofNat 64 (16 * (if (E.vars 2).toNat % 256 = 0 then 1 else 0)) :=
  fix_val _ h

/-- The classic transcript through writes in the frame. -/
theorem trFr (hc : RoundPoly.Pre m) {d d' : DataMem} {ds : List (List (BitVec 64))} (h : Tr m d ds)
    (hf : SameOutside d d' fun a => ∃ c ∈ [(fb (E0 m) 48, 48)], In c a) (hk : Kept d d') : Tr m d' ds := by
  obtain ⟨hW, h0, -⟩ := geo hc
  exact RoundPoly.trKeep hc h (a := rspOf m - BitVec.ofNat 64 48) (len := 48)
    (by rw [toNat_below (by omega_only [h0])]; omega_only [hW, h0])
    (by rw [toNat_below (by omega_only [h0])]; omega_only [h0])
    (hf.mono fun a ⟨c, hc, h⟩ => by rw [List.mem_singleton.mp hc] at h; exact h) hk

/-- The frame and the return slot are in the window. -/
theorem frameW (hc : RoundPoly.Pre m) {a : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 48) 56 a) :
    InRange (W 648 m) (stack + 656) a := by
  obtain ⟨hW, h0, w0, -⟩ := geo hc
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  rw [inRange_iff (by omega_only [hF, h0, hW, w0])] at h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h, hF, hW, h0]

/-- **The entry**: the pushes, the registers of the loop, to the head over the erased entry. -/
theorem entryE (hp : Placed code k) (hv : PreV m) :
    Eventually stepX (fun st => ∃ g, At2H k (E0 m) 48 (OA m ++ xJ m (XB m)) c1 (I m 0 0) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hcl := hv.toClassic
  have hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cE.regions (entryG m 48 []))[r]? = some (b, n) →
      ∀ a, InRange b n a → ¬XB m a := fun r b n hb a ha => by
    have hb' : [(rspOf m - BitVec.ofNat 64 48, 56)][r]? = some (b, n) := hb
    rcases r with _ | r <;> simp at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact winOut hcl (frameW hcl ha)
  have hXr : ∀ i < 8, ¬XB m (rspOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    obtain ⟨hW, h0, w0, -⟩ := geo hcl
    refine winOut hcl ?_ hx
    rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [w0, hW, h0, hi])]
    omega_only [hW, h0, hi]
  have hXH : ∀ x ∈ cE.H k (entryG m 48 []) m, ∀ a, InRange x.1 x.2 a → ¬XB m a := fun x hx a ha hxa => by
    have hx' : x ∈ [(xsP m, 16 * nOf m)] := heapAt (k := k) hv ▸ hx
    obtain rfl := List.mem_singleton.mp hx'
    obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, -⟩ := geo hcl
    rw [inRange_iff x0] at ha
    rcases inX hcl hxa with h1 | ⟨hcap, h1, h2⟩
    · omega_only [ha, h1, xS]
    · have := hcl.xB hcap
      unfold Apart at this
      omega_only [ha, h1, h2, this]
  have hE := At2H.erase (entryA (k := k) hv) hX hXr hXH
  have hfix : fixT.eval (cE.envAt k (entryG m 48 []) m) = BitVec.ofNat 64 (16 * fixOf m) := by
    have h1 := hcl.eq1
    unfold RoundPoly.eqOf at h1
    rw [fixT_eval (by show (reg m .rcx).toNat % 256 ≤ 1; exact h1)]
    rfl
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hE c1 (I m 0 0) [I, hfix] with named pre (
      have hfr := At2H.leafFr hE rfl hm (by decide +kernel)
      have hTr : Tr m st'.data.dmem (doneL m 0) := trFr hcl (RoundPoly.tr_zero hcl) hfr (hm.kept hE.wf)
      have hn := hcl.n1
      have hn18 : (E0 m).regs.get64 .rdx * 16#64 = BitVec.ofNat 64 (16 * nOf m) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
        simp [nOf, reg, Nat.mul_comm]
        rfl))

end

end

end X86.Auto.ARP
