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
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL fixOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **The erased set misses every other cell**: the stack's, the coefficients', the round constants'. -/
theorem xbOut (hv : PreV m) {c : Rng} (hc : (∃ i, (own m)[i]? = some c ∧ i ≠ 1) ∨ c ∈ ro m) {a : BitVec 64}
    (h : In c a) : ¬XB m a := by
  have hout := hv.ps.outX (iS := 1) rfl hc h
  rintro (h' | h')
  · exact hout.1 (in_wi (wi_off (geoV hv).s0 (by decide) (by decide)) (geoV hv).s0 h')
  · exact hout.2 h'

theorem winOut (hv : PreV m) {a : BitVec 64} (h : In (W 648 m, stack + 656) a) : ¬XB m a :=
  xbOut hv (.inl ⟨0, rfl, by decide⟩) h

/-- The window below the frame, at the erased entry. -/
theorem allocWin (hv : PreV m) : AllocWin (E0 m) 48 600 := by
  have hS := hv.ps.sepO
  have hWm : (W 648 m, stack + 656) ∈ own m ++ ro m := by simp [own]
  have e : winBase (E0 m) 48 600 = W 648 m := winBase_eq m
  have h0 := hv.sp
  refine ⟨by show stack + 600 + 48 ≤ (rspOf m).toNat; omega_only [h0], ?_, ?_, ?_, hv.df⟩
  · rw [e]
    intro i hi
    rw [eraseM_out (winOut hv (in_off _ (by omega_only [hi])))]
    exact hS.map _ hWm i (by dsimp only; omega_only [hi])
  · rw [e]
    exact (hS.nw _ hWm).mono (by omega)
  · rw [e]
    exact (hS.reg _ hWm).mono (by dsimp only; omega) (Nat.le_refl _)

omit [XHostV] [AllocModel] in
theorem ev_shl4 [Labels] (env : Env) (x : Sym) (h : (x.eval env).toNat * 2 ^ 4 < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit 4)).eval env).toNat = (x.eval env).toNat * 2 ^ 4 := by
  rw [ev_bin, ev_lit, EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The heap ranges at the entry: the coefficients. -/
theorem heapAt (hv : PreV m) :
    heapOf heapE ((Cut2.entry 48 [] [] []).envAt k (entryG m 48 []) m) = [(xsP m, 16 * nOf m)] := by
  have hn := hv.fit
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
  obtain ⟨hW, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, -⟩ := geoV hv
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  have hS : Sep m.dmem (entryCells m 48 [] ++ [(xsP m, 16 * nOf m)]) [] := by
    refine Sep.toOwn (hv.ps.sepO.sub (own' := entryCells m 48 []) (ro' := [(xsP m, 16 * nOf m)]) (I := [0])
      (J := [2]) (by decide) (.cons ⟨_, rfl, ?_⟩ .nil) (.cons ⟨_, rfl, wi_refl _⟩ .nil) (by decide))
    show Within (rspOf m - BitVec.ofNat 64 48) 56 (W 648 m) (stack + 656)
    unfold Within
    omega_only [hF, hW, h0]
  refine At2H.entryH (rest := []) (ro := []) (H := [(xsP m, 16 * nOf m)]) (hs := heapE) hS (by simp) ?_ ?_
    (allocWin hv).onw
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

omit [XHostV] [AllocModel] in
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

omit [XHostV] [AllocModel] in
theorem fixT_eval [Labels] {E : Env} (h : (E.vars 2).toNat % 256 ≤ 1) :
    fixT.eval E = BitVec.ofNat 64 (16 * (if (E.vars 2).toNat % 256 = 0 then 1 else 0)) :=
  fix_val _ h

/-- The frame below the return slot is in the stack below it. -/
theorem frWi (hv : PreV m) : Wi (fb (E0 m) 48, 48) (W 648 m, stack + 648) := by
  obtain ⟨hW, h0, -⟩ := geoV hv
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  show Within (rspOf m - BitVec.ofNat 64 48) 48 (W 648 m) (stack + 648)
  unfold Within
  omega_only [hF, hW, h0]

/-- The frame and the return slot are in the window. -/
theorem frameW (hv : PreV m) {a : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 48) 56 a) :
    In (W 648 m, stack + 656) a := by
  obtain ⟨hW, h0, w0, -⟩ := geoV hv
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  rw [inRange_iff (by omega_only [hF, h0, hW, w0])] at h
  show InRange _ _ _
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h, hF, hW, h0]

/-- **The entry**: the pushes, the registers of the loop, to the head over the erased entry. -/
theorem entryE (hp : Placed code k) (hv : PreV m) :
    Eventually stepX (fun st => ∃ g, At2H k (E0 m) 48 (OA m ++ xJ m (XB m)) c1 (I m 0 0) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hX : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cE.regions (entryG m 48 []))[r]? = some (b, n) →
      ∀ a, InRange b n a → ¬XB m a := fun r b n hb a ha => by
    have hb' : [(rspOf m - BitVec.ofNat 64 48, 56)][r]? = some (b, n) := hb
    rcases r with _ | r <;> simp at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact winOut hv (frameW hv ha)
  have hXr : ∀ i < 8, ¬XB m (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨hW, h0, w0, -⟩ := geoV hv
    refine winOut hv ?_
    show InRange _ _ _
    rw [inRange_iff (by omega_only [w0]), toNat_add_ofNat _ _ (by omega_only [w0, hW, h0, hi])]
    omega_only [hW, h0, hi]
  have hXH : ∀ x ∈ cE.H k (entryG m 48 []) m, ∀ a, InRange x.1 x.2 a → ¬XB m a := fun x hx a ha => by
    have hx' : x ∈ [(xsP m, 16 * nOf m)] := heapAt (k := k) hv ▸ hx
    obtain rfl := List.mem_singleton.mp hx'
    exact xbOut hv (.inr (by simp [ro])) ha
  have hE := At2H.erase (entryA (k := k) hv) hX hXr hXH
  have hfix : fixT.eval (cE.envAt k (entryG m 48 []) m) = BitVec.ofNat 64 (16 * fixOf m) := by
    have h1 := hv.eq1
    unfold RoundPoly.eqOf at h1
    rw [fixT_eval (by show (reg m .rcx).toNat % 256 ≤ 1; exact h1)]
    rfl
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hE c1 (I m 0 0) [I, hfix] with named pre (
      have hPs : Ps m (doneL m 0) st'.data.dmem :=
        psLeaf hv (ps_zero hv) (frWi hv) (At2H.leafFr hE rfl hm (by decide +kernel)) (hm.kept hE.wf)
      have hn := hv.n1
      have hn18 : (E0 m).regs.get64 .rdx * 16#64 = BitVec.ofNat 64 (16 * nOf m) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
        simp [nOf, reg, Nat.mul_comm]
        rfl))

end

end

end X86.Auto.ARP
