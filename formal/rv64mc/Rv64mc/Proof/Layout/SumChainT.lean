/-
  Rv64mc.Proof.Layout.SumChainT

  `<Form>::sum` over `array::IntoIter<Form, 3>.chain(array::IntoIter<Form, 2>)` (function 203) is total. The chain
  (`a1`) is two `Option<IntoIter>`s, each tagged `1` when present: the first's 88 bytes at `a1 + 8` are copied into the
  frame (`memcpy`), its alive range walked from `Form::zero()`, each element added to the sum (`<Form as Add>::add`)
  (`loop1`, from instruction 46), the rest dropped (`partial_drop`, a no-op); then the second's 64 bytes are copied
  word by word into the same slot (`seg2`, from instruction 75, `after_cp2`) and walked likewise (`loop2`, from
  instruction 100). The sum lives in registers between the `add`s (`FormRegT`) and is stored at `sret` at the end
  (`SumChainPartsT.fin`): a `Form` whose whole block the call allocated (`SumArr3T.PostT`). A safety-only contract
  (class D); the parts without a loop are in `SumChainPartsT`.

  ## Main definitions

  * `Regs1`, `LInv1`, `Kept2`, `cp2`, `Regs2`, `LInv2`, `pro`

  ## Main results

  * `loop2`, `after_cp2`, `seg2`, `loop1`, `after_cp`, `total`
-/

import Rv64mc.Proof.Layout.SumChainPartsT

namespace Rv64mc.Proof.Layout.SumChainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost)
open Rv64mc.Proof.Layout.FormRegT (FormR FreshR zeroR)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumChainPartsT
open Rv64mc.Gen.Verifier.Layout.Form.SumChainIntoIterFormN3IntoIterFormN2 (Link tmpl)

variable {env : Env}

/-- The cursor's first value, `24 J + 16` past `b`. -/
theorem p0 {J b : Word} (hJ : J.toNat ≤ 3) (hb : b.toNat + 128 < 2 ^ 64) :
    (J <<< 4 + J <<< 3 + b + 16#64).toNat = b.toNat + 24 * J.toNat + 16 := by
  have h4 : (J <<< 4).toNat = 16 * J.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h3 : (J <<< 3).toNat = 8 * J.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_add, h4, h3, BitVec.toNat_ofNat]
  omega

/-- The cursor is the `J`-th element. -/
theorem cur {P top : Word} {j : Nat} (h272 : 272 ≤ top.toNat)
    (hP : P.toNat = top.toNat - 248 + 24 * j) : P = el top j := by
  have o248 := top_sub (top := top) (c := 18446744073709551368#64) (k := 248) rfl (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold el; rw [toNat_add_ofNat (by omega), o248, hP]

/-- A word `16` past `P` in the stack window. -/
theorem win16 {P top : Word} (h1 : P.toNat + 24 ≤ top.toNat) (h2 : 0xa0000000 ≤ P.toNat)
    (h3 : top.toNat ≤ 0xc0000000) : inWindow (P + 16#64) 8 = true := by
  rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega

theorem win8 {P top : Word} (h1 : P.toNat + 24 ≤ top.toNat) (h2 : 0xa0000000 ≤ P.toNat)
    (h3 : top.toNat ≤ 0xc0000000) : inWindow (P + 8#64) 8 = true := by
  rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega

/-! ## The second loop -/

/-- The registers at the second loop's head (instruction 100). -/
def Regs2 (top : Word) (regs R : Reg → Word) (J E P c q l : Word) : Prop :=
  R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551368#64 ∧ R .x18 = E ∧
    R .x19 = J ∧ R .x20 = top + 18446744073709551488#64 ∧ R .x21 = l ∧ R .x22 = c ∧ R .x23 = q ∧ R .x24 = P

/-- **The second loop's invariant** with `k + 1` elements left. -/
def LInv2 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ J E P c q l, Regs2 top regs R J E P c q l ∧ E.toNat ≤ 2 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 2

set_option rv_sym.heap true in
/-- **The second loop**, an element a pass, from its head (instruction 100) to the exit. -/
theorem loop2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ k R M, LInv2 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := fin hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv2 env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, hR, hE, hkJ, hP, hFR, hf, hB, hEl⟩ := hI
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hJ : J.toNat < 2 := by omega
  have he : P = el top J.toNat := cur (by omega) hP
  have hOE := hEl J.toNat hJ
  have hP8 : inWindow (P + 8#64) 8 = true := win8 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hP16 : inWindow (P + 16#64) 8 = true := win16 (by omega) (by have := hW.nextAddr_ge; omega) htl
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top 2 := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → ElE env m M (el top J.toNat) := fun _ => hOE
  rv_introT hR
  rv_symT hp stop [256] with [hL, hnA] using [hadd, hdrop]
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_17]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hP]; omega
  · obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [(offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1]; omega) (by
        rw [(offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1]; omega) B2 R2 F2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_16]; simp only [MachineState.code_setMem]; exact hc2)
    exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4

/-! ## Between the loops: the second iterator copied into the frame -/

/-- The registers at instruction 75: the stack pointer, `sret`, the chain, the sum `(c, q, l)`. -/
def Kept2 (top : Word) (regs R : Reg → Word) (c q l : Word) : Prop :=
  R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧ R .x21 = l ∧ R .x22 = c ∧
    R .x23 = q

/-- The second iterator's eight words (from `a + 104`) stored at `top - 264`, in the code's order. -/
def cp2 (M : MachineState) (top a : Word) : MachineState :=
  (((((((M.setMem (top + 18446744073709551384#64) (M.getMem (a + 136#64))).setMem (top + 18446744073709551392#64)
    (M.getMem (a + 144#64))).setMem (top + 18446744073709551400#64) (M.getMem (a + 152#64))).setMem
    (top + 18446744073709551408#64) (M.getMem (a + 160#64))).setMem (top + 18446744073709551352#64)
    (M.getMem (a + 104#64))).setMem (top + 18446744073709551360#64) (M.getMem (a + 112#64))).setMem
    (top + 18446744073709551368#64) (M.getMem (a + 120#64))).setMem (top + 18446744073709551376#64)
    (M.getMem (a + 128#64))

/-- `top - k` for the copy's words. -/
theorem offC {top : Word} (h : 272 ≤ top.toNat) :
    (top + 18446744073709551384#64).toNat = top.toNat - 232 ∧ (top + 18446744073709551392#64).toNat = top.toNat - 224 ∧
    (top + 18446744073709551400#64).toNat = top.toNat - 216 ∧ (top + 18446744073709551408#64).toNat = top.toNat - 208 ∧
    (top + 18446744073709551352#64).toNat = top.toNat - 264 ∧ (top + 18446744073709551360#64).toNat = top.toNat - 256 ∧
    (top + 18446744073709551368#64).toNat = top.toNat - 248 ∧ (top + 18446744073709551376#64).toNat = top.toNat - 240 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- A memory `Base` from `m` agrees with `m` below `NEXT` at entry and at or above `top`. -/
theorem base_keep {m M : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 272 ≤ top.toNat) (hB : Base env m top ret regs M) :
    ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x := by
  have hlay := env.layout
  have htl := hW.top_le
  have hF := hB.1
  intro x hx
  exact hF.2.2 x fun hw => by
    have := hF.1; have := hF.2.1
    rcases hw with hw | hw | hw | hw
    · omega
    · omega
    · rw [hw] at hx; omega
    · exact hw

/-- **After the second iterator's copy**: `Base`, the sum, its two elements, its alive range's bounds. -/
theorem after_cp2 {m M : MachineState} {top ret c q l : Word} {regs : Reg → Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11 + 96#64) = 1#64)
    (hB : Base env m top ret regs M) (hR : FormR env M c q l)
    (hf : FreshR c q (env.next m).toNat (env.next M).toNat) :
    Base env m top ret regs (cp2 M top (regs .x11)) ∧ FormR env (cp2 M top (regs .x11)) c q l ∧
      FreshR c q (env.next m).toNat (env.next (cp2 M top (regs .x11))).toNat ∧
      Elems env m (cp2 M top (regs .x11)) top 2 ∧
      (M.getMem (regs .x11 + 104#64)).toNat ≤ (M.getMem (regs .x11 + 112#64)).toNat ∧
      (M.getMem (regs .x11 + 112#64)).toNat ≤ 2 := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, -, hP⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hJE, hE2, hO⟩ := hP htag
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨c232, c224, c216, c208, c264, c256, c248, c240⟩ := offC (top := top) (by omega)
  have kB := base_keep hW hlim hB
  have eA : ∀ k, k < 168 → (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have kA : ∀ k, k < 168 → M.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) :=
    fun k hk => kB _ (.inr (by rw [eA k hk]; omega))
  have st : ∀ (N : MachineState) (x v : Word), top.toNat - 272 ≤ x.toNat → x.toNat + 8 ≤ top.toNat - 104 →
      Base env m top ret regs N → FormR env N c q l → FreshR c q (env.next m).toNat (env.next N).toNat →
      Base env m top ret regs (N.setMem x v) ∧ FormR env (N.setMem x v) c q l ∧
        FreshR c q (env.next m).toNat (env.next (N.setMem x v)).toNat :=
    fun N x v h1 h2 b r f => store_ok hW hlim h1 h2 b r f
  have S : Base env m top ret regs (cp2 M top (regs .x11)) ∧ FormR env (cp2 M top (regs .x11)) c q l ∧
      FreshR c q (env.next m).toNat (env.next (cp2 M top (regs .x11))).toNat := by
    unfold cp2
    obtain ⟨b, r,
        f⟩ := st _ (top + 18446744073709551384#64) (M.getMem (regs .x11 + 136#64)) (by omega) (by omega) hB hR hf
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551392#64) (M.getMem (regs .x11 + 144#64)) (by omega) (by omega) b r f
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551400#64) (M.getMem (regs .x11 + 152#64)) (by omega) (by omega) b r f
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551408#64) (M.getMem (regs .x11 + 160#64)) (by omega) (by omega) b r f
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551352#64) (M.getMem (regs .x11 + 104#64)) (by omega) (by omega) b r f
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551360#64) (M.getMem (regs .x11 + 112#64)) (by omega) (by omega) b r f
    obtain ⟨b, r, f⟩ := st _ (top + 18446744073709551368#64) (M.getMem (regs .x11 + 120#64)) (by omega) (by omega) b r f
    exact st _ (top + 18446744073709551376#64) (M.getMem (regs .x11 + 128#64)) (by omega) (by omega) b r f
  have kC : ∀ x : Word, (x.toNat < top.toNat - 264 ∨ top.toNat - 200 ≤ x.toNat) →
      (cp2 M top (regs .x11)).getMem x = M.getMem x := fun x hx => by
    unfold cp2; repeat rw [get_ne (by omega)]
  have nC : (env.next (cp2 M top (regs .x11))).toNat = (env.next M).toNat := by
    rw [show env.next (cp2 M top (regs .x11)) = env.next M from kC _ (.inl (by have := hW.nextAddr_ge; omega))]
  have nM := hB.1.1
  have xM := hB.1.2.1
  have w : ∀ j, j < 6 → (cp2 M top (regs .x11)).getMem (top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * j)) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (120 + 8 * j)) := fun j hj => by
    rw [← kA _ (by omega)]
    have e : ∀ x : Word, x.toNat = top.toNat - 248 + 8 * j →
        x = top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * j) := fun x hx =>
      BitVec.eq_of_toNat_eq (by rw [hx, toNat_add_ofNat (by omega), c248])
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← e (top + 18446744073709551368#64) (by rw [c248]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551376#64) (by rw [c240]; omega)]; unfold cp2
      rw [MachineState.getMem_setMem_eq]
    · rw [← e (top + 18446744073709551384#64) (by rw [c232]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551392#64) (by rw [c224]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551400#64) (by rw [c216]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
    · rw [← e (top + 18446744073709551408#64) (by rw [c208]; omega)]; unfold cp2
      repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  have a112 : regs .x11 + 104#64 + 8#64 = regs .x11 + 112#64 := by rw [BitVec.add_assoc]; rfl
  rw [a112] at hJE hE2
  refine ⟨S.1, S.2.1, S.2.2, fun i hi => ?_, by rw [kA 104 (by omega), kA 112 (by omega)]; exact hJE,
    by rw [kA 112 (by omega)]; exact hE2⟩
  have hF := hO i hi
  have eS : regs .x11 + 104#64 + BitVec.ofNat 64 (24 * i + 16) = regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i)) :=
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [eA 104 (by omega)]; omega), eA 104 (by omega), eA _ (by omega)]; omega)
  rw [eS] at hF
  have eE : (el top i).toNat = top.toNat - 248 + 24 * i := by unfold el; rw [toNat_add_ofNat (by omega), c248]
  have ew : ∀ c, c < 3 → el top i + BitVec.ofNat 64 (8 * c) =
      top + 18446744073709551368#64 + BitVec.ofNat 64 (8 * (3 * i + c)) := fun c hc =>
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), eE, toNat_add_ofNat (by omega), c248]; omega)
  have es : ∀ c, c < 3 → regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i)) + BitVec.ofNat 64 (8 * c) =
      regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i + c)) := fun c hc =>
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by rw [eA _ (by omega)]; omega), eA _ (by omega), eA _ (by omega)]; omega)
  have g : ∀ c, c < 3 → (cp2 M top (regs .x11)).getMem (el top i + BitVec.ofNat 64 (8 * c)) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (120 + 8 * (3 * i)) + BitVec.ofNat 64 (8 * c)) := fun c hc => by
    rw [ew c hc, es c hc]; exact w _ (by omega)
  have g0 := g 0 (by omega)
  have g1 := g 1 (by omega)
  have g2 := g 2 (by omega)
  have z0 : ∀ x : Word, x + BitVec.ofNat 64 (8 * 0) = x := fun x => BitVec.add_zero x
  rw [z0, z0] at g0
  have hfoot := hF.foot
  obtain ⟨G, ep, el'⟩ := StateDerivedT.FormT.move (d := el top i) hF (by have := S.1.1.1; omega)
    (.inr ⟨by omega, by omega⟩) (by omega) g0 g1 g2
    fun x l1 l2 => by
      rw [kC x (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))]
      exact kB x (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
  refine ⟨G, ?_⟩
  rw [ep, el']
  rcases hfoot with h | ⟨-, h, -⟩
  · exact .inl h
  · exact .inr h

set_option rv_sym.heap true in
/-- **Between the loops** (instruction 75): the second iterator copied into the frame, then its loop or the exit. -/
theorem seg2 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hloop : ∀ k R M, LInv2 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat → m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩ := by
  intro R M c q l hK hB hFR hf htag
  have hfin := fin hp hL hk hW h16 hlim hpre h2
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have ha := hpre.2.2.1
  rw [h2] at ha
  unfold StackObj at ha
  obtain ⟨B1, R1, F1, E1, hJE, hE2⟩ := after_cp2 hW h16 hlim hpre h2 htag hB hFR hf
  have hc1 : (cp2 M top (regs .x11)).code = m.code := by
    unfold cp2; simp only [MachineState.code_setMem]; exact hB.2.2.2
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace B1 : True → Base env m top ret regs (cp2 M top (regs .x11)) := fun _ => B1
  replace R1 : True → FormR env (cp2 M top (regs .x11)) c q l := fun _ => R1
  replace E1 : True → Elems env m (cp2 M top (regs .x11)) top 2 := fun _ => E1
  rv_introT hK
  rv_symT hp stop [200, 256] with [hL] using [hdrop]
  · exact (B1 trivial).2.2.1
  · exact (hB trivial).1.2.1
  · obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) (B1 trivial) (R1 trivial) F1 hret1_14 hret1_15
      (by rw [hret1_16]; exact hc1)
    exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4
  · have hne : (M.getMem (regs .x11 + 104#64)).toNat ≠ (M.getMem (regs .x11 + 112#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    have c264 := (offC (top := top) (by omega)).2.2.2.2.1
    refine hloop ((M.getMem (regs .x11 + 112#64)).toNat - (M.getMem (regs .x11 + 104#64)).toNat - 1) _ _
      ⟨M.getMem (regs .x11 + 104#64), M.getMem (regs .x11 + 112#64), M.getMem (regs .x11 + 104#64) <<< 4 +
        M.getMem (regs .x11 + 104#64) <<< 3 + (top + 18446744073709551352#64) + 16#64, c, q, l,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE2, by omega, ?_, R1 trivial, F1, B1 trivial, E1 trivial⟩
    rw [p0 (by omega) (by omega), c264]; omega

/-! ## The first loop -/

/-- The registers at the first loop's head (instruction 46); `T` the second iterator's tag. -/
def Regs1 (top : Word) (regs R : Reg → Word) (J E P c q l T : Word) : Prop :=
  R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧ R .x18 = E ∧
    R .x19 = top + 18446744073709551368#64 ∧ R .x20 = J ∧ R .x21 = l ∧ R .x22 = c ∧ R .x23 = q ∧ R .x24 = T ∧
    R .x25 = 1#64 ∧ R .x26 = top + 18446744073709551488#64 ∧ R .x27 = P

/-- **The first loop's invariant** with `k + 1` elements left. -/
def LInv1 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ J E P c q l T, Regs1 top regs R J E P c q l T ∧ E.toNat ≤ 3 ∧ k + 1 + J.toNat = E.toNat ∧
    P.toNat = top.toNat - 248 + 24 * J.toNat ∧ FormR env M c q l ∧
    FreshR c q (env.next m).toNat (env.next M).toNat ∧ Base env m top ret regs M ∧ Elems env m M top 3 ∧
    (T = 1#64 → m.getMem (regs .x11 + 96#64) = 1#64)

set_option rv_sym.heap true in
/-- **The first loop**, an element a pass, from its head (instruction 46) to the drop and the second iterator or the
    exit. -/
theorem loop1 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 272 + needA ≤ need)
    (hadd : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop)
    (hdrop : DropSpecT env p L.partialDrop.idx 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hseg : ∀ R M c q l, Kept2 top regs R c q l → Base env m top ret regs M → FormR env M c q l →
      FreshR c q (env.next m).toNat (env.next M).toNat → m.getMem (regs .x11 + 96#64) = 1#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv1 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hfin := fin hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv1 env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨J, E, P, c, q, l, T, hR, hE, hkJ, hP, hFR, hf, hB, hEl, hT⟩ := hI
  have hWM : Windows env top M := hW.after hB.2.2.2 hB.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hJ : J.toNat < 3 := by omega
  have he : P = el top J.toNat := cur (by omega) hP
  have hOE := hEl J.toNat hJ
  have hP8 : inWindow (P + 8#64) 8 = true := win8 (by omega) (by have := hW.nextAddr_ge; omega) htl
  have hP16 : inWindow (P + 16#64) 8 = true := win16 (by omega) (by have := hW.nextAddr_ge; omega) htl
  replace hB : True → Base env m top ret regs M := fun _ => hB
  replace hEl : True → Elems env m M top 3 := fun _ => hEl
  replace hFR : True → FormR env M c q l := fun _ => hFR
  replace hOE : True → ElE env m M (el top J.toNat) := fun _ => hOE
  rv_introT hR
  rv_symT hp stop [150, 256] with [hL, hnA] using [hadd, hdrop]
  · exact hP8
  · exact hP16
  · have := (hB trivial).2.2.1
    obtain ⟨o112, o120, o128, o136, o144, o152, -⟩ := offL (top := top) (by omega)
    repeat (first | exact this | refine Env.static_setMem_stack ?_ (by omega))
  · exact (hB trivial).1.2.1
  · unfold APre
    exact pre_add hW h16 hlim (hB trivial) (hFR trivial) hf hJ (by omega) (hOE trivial) he _ rfl rfl rfl rfl rfl
  all_goals
    have hc2 : m1.code = m.code := by
      rw [hret1_17]; simp only [MachineState.code_setMem]; exact (hB trivial).2.2.2
    obtain ⟨B2, E2, R2, F2⟩ := post_add (P := P) hW hlim (by omega) (hB trivial) (hEl trivial) hf hret1_14 hret1_16
      rfl rfl rfl hret1_15 hc2
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨J + 1#64, E, P + 24#64, _, _, _, T,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hE, ?_, ?_, R2, F2, B2, E2, hT⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega), hP]; omega
  all_goals
    have c264 := (offL (top := top) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨B3, R3, F3⟩ := store_ok (x := top + 18446744073709551352#64) (v := E) hW hlim
      (by rw [c264]; omega) (by rw [c264]; omega) B2 R2 F2
    obtain ⟨B4, R4, F4⟩ := drop_ok hW hlim (fun _ h => h) B3 R3 F3 hret2_14 hret2_15
      (by rw [hret2_16]; simp only [MachineState.code_setMem]; exact hc2)
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4
  · exact hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4 (hT hc)

/-! ## The entry: the prologue, the first iterator's copy -/

/-- The prologue's thirteen stores. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem
    (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64) (regs .x24)).setMem
    (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64) (regs .x26)).setMem
    (top + 18446744073709551512#64) (regs .x27)

theorem pro_get {m : MachineState} {top ret x : Word} {regs : Reg → Word} (h : 272 ≤ top.toNat)
    (hx : top.toNat ≤ x.toNat ∨ x.toNat < top.toNat - 104) : (pro m top ret regs).getMem x = m.getMem x := by
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o88, o96, o104⟩ := offS (top := top) h
  unfold pro
  repeat rw [get_ne (by omega)]

/-- **The prologue**: the frame, the saved words, the static data, the code. -/
theorem pro_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hS : env.Static m) :
    Base env m top ret regs (pro m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o8, o16, o24, o32, o40, o48, o56, o64, o72, o80, o88, o96, o104⟩ := offS (top := top) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pro
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact Tactic.frame_refl hnx
  · unfold pro Slots
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat rw [get_ne (by omega)]) <;>
      rw [MachineState.getMem_setMem_eq]
  · unfold pro
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold pro; simp only [MachineState.code_setMem]

/-- **After the first iterator's copy**: `Base`, its three elements, its alive range's bounds. -/
theorem after_cp {m m1 : MachineState} {top ret : Word} {regs R : Reg → Word}
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 272 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (htag : m.getMem (regs .x11) = 1#64)
    (hB : Base env m top ret regs (pro m top ret regs))
    (d : env.Frame (top + 18446744073709551344#64) (CopyOut R (pro m top ret regs)) (pro m top ret regs) m1)
    (r10 : R .x10 = top + 18446744073709551352#64) (r12 : R .x12 = 88#64)
    (hcp : ∀ k, k < 88 → m1.getByte (top + 18446744073709551352#64 + BitVec.ofNat 64 k) =
      (pro m top ret regs).getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k))
    (hS1 : env.Static m1) (hc1 : m1.code = m.code) :
    Base env m top ret regs m1 ∧ Elems env m m1 top 3 ∧
      m1.getMem (top + 18446744073709551352#64) = m.getMem (regs .x11 + 8#64) ∧
      m1.getMem (top + 18446744073709551360#64) = m.getMem (regs .x11 + 16#64) ∧
      (m.getMem (regs .x11 + 8#64)).toNat ≤ (m.getMem (regs .x11 + 16#64)).toNat ∧
      (m.getMem (regs .x11 + 16#64)).toNat ≤ 3 := by
  obtain ⟨-, -, ⟨ha1, ha2⟩, hal, hP, -⟩ := hpre
  rw [h2] at ha1
  obtain ⟨hJE, hE3, hO⟩ := hP htag
  have a16 : regs .x11 + 8#64 + 8#64 = regs .x11 + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [a16] at hJE hE3
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
    offL (top := top) (by omega)
  obtain ⟨hF0, hsl, -, -⟩ := hB
  have oc : ∀ x : Word, CopyOut R (pro m top ret regs) x → top.toNat - 264 ≤ x.toNat ∧ x.toNat < top.toNat - 176 :=
    fun x hx => by
      unfold CopyOut DwordsOf InRange at hx
      rw [r10, r12, toNat_alignToDword] at hx
      simp only [BitVec.toNat_ofNat] at hx
      omega
  have F1 : env.Frame top Tactic.F m m1 := hF0.trans d (by omega) fun x hx => .inl (by have := oc x hx; omega)
  have k1 : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → m1.getMem x = m.getMem x :=
    fun x hx => F1.2.2 x fun hw => by
      have := F1.1; have := F1.2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have hcp' : ∀ k, k < 88 → m1.getByte (top + 18446744073709551352#64 + BitVec.ofNat 64 k) =
      m.getByte (regs .x11 + 8#64 + BitVec.ofNat 64 k) := fun k hk => by
    have ha : top.toNat ≤ (alignToDword (regs .x11 + 8#64 + BitVec.ofNat 64 k)).toNat := by
      have e1 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
      have e2 : (regs .x11 + 8#64 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + 8 + k := by
        rw [toNat_add_ofNat (by omega), e1]
      rw [toNat_alignToDword, e2]; omega
    rw [hcp k hk]
    unfold MachineState.getByte
    rw [pro_get (by omega) (.inl ha)]
  have cw : ∀ w, w < 11 → m1.getMem (top + 18446744073709551352#64 + BitVec.ofNat 64 (8 * w)) =
      m.getMem (regs .x11 + 8#64 + BitVec.ofNat 64 (8 * w)) := fun w hw =>
    SumFlatT.cp_word (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) (by omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) hcp'
  have w0 := cw 0 (by omega)
  have w1 := cw 1 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at w0
  refine ⟨⟨F1, hsl.keep (by omega) fun x l1 l2 => ?_, hS1, hc1⟩, fun i hi => ?_, by simpa using w0, ?_, hJE, hE3⟩
  · exact fkeep d (.inr (by omega)) (.inr (by have := d.2.1; omega)) (fun e => by rw [e] at l1; omega)
      fun h => by have := oc _ h; omega
  · have eS : el top i = top + 18446744073709551352#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
      unfold el; apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat (a := top + 18446744073709551368#64) (by omega),
        toNat_add_ofNat (a := top + 18446744073709551352#64) (by omega), o248, o264]; omega
    have eT : regs .x11 + 8#64 + BitVec.ofNat 64 (24 * i + 16) =
        regs .x11 + 8#64 + BitVec.ofNat 64 (8 * (2 + 3 * i)) := by
      rw [show 24 * i + 16 = 8 * (2 + 3 * i) by omega]
    have g : ∀ c, c < 3 → m1.getMem (el top i + BitVec.ofNat 64 (8 * c)) =
        m.getMem (regs .x11 + 8#64 + BitVec.ofNat 64 (24 * i + 16) + BitVec.ofNat 64 (8 * c)) := fun c hc => by
      rw [eS, eT, ← PairFormT.add_split (top + 18446744073709551352#64), ← PairFormT.add_split (regs .x11 + 8#64),
        show 8 * (2 + 3 * i) + 8 * c = 8 * (2 + 3 * i + c) by omega]
      exact cw (2 + 3 * i + c) (by omega)
    have eE : (el top i).toNat = top.toNat - 248 + 24 * i := by
      unfold el; rw [toNat_add_ofNat (by omega), o248]
    have g0 : m1.getMem (el top i) = m.getMem (regs .x11 + 8#64 + BitVec.ofNat 64 (24 * i + 16)) := by
      rw [eS, eT]; exact cw (2 + 3 * i) (by omega)
    have hF := hO i hi
    have hfoot := hF.foot
    obtain ⟨G, ep, el'⟩ := StateDerivedT.FormT.move (d := el top i) hF F1.1 (.inr ⟨by omega, by omega⟩)
      (by rw [eE]; omega) g0 (g 1 (by omega)) (g 2 (by omega))
      fun x l1 l2 => k1 x (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
    refine ⟨G, ?_⟩
    rw [ep, el']
    rcases hfoot with h | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr h
  · rw [show top + 18446744073709551352#64 + BitVec.ofNat 64 (8 * 1) = top + 18446744073709551360#64 from by
      rw [BitVec.add_assoc]; rfl, show regs .x11 + 8#64 + BitVec.ofNat 64 (8 * 1) = regs .x11 + 16#64 from by
      rw [BitVec.add_assoc]; rfl] at w1
    exact w1

set_option rv_sym.heap true in
/-- **The sum over the chained iterators is total**, with 272 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM : Nat} (hnA : 272 + needA ≤ need) (hnM : 272 + needM ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hadd : FormAddT.SpecT env p L.add.idx needA)
    (hdrop : DropSpecT env p L.partialDrop.idx 0) :
    SpecT env p i need := by
  have hadd' : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop := by
    unfold APre APost; exact hadd
  suffices h : HoldsT env p i need (PreS env) (PostT env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [92, 150, 256] with [hL, hnA, hnM] using [hcp, hdrop]
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have ha := hP.2.2.1
    have hal := hP.2.2.2.1
    rw [hpre_2] at ha
    unfold StackObj at ha
    have hB0 := pro_ok (ret := ret) (regs := regs) hpre_8 hlim hpre_5 hpre_4
    have hfin := fin hp hL hk hpre_8 hpre_7 hlim hP hpre_2
    have hl2 := loop2 hp hL hnA hadd' hdrop hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2
    have hseg := seg2 hp hL hdrop hk hpre_8 hpre_7 hlim hP hpre_2 hl2
    have hl1 := loop1 hp hL hnA hadd' hdrop hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2 hseg
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try (rw [inWindow_iff, toNat_add_ofNat (by omega)]; omega)
  all_goals try (rw [toNat_add_ofNat (by omega)]; omega)
  all_goals try omega
  all_goals
    obtain ⟨o112, o120, o128, o136, o144, o152, o160, o168, o176, o248, o256, o264, o272⟩ :=
      offL (top := top) (by omega)
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have e96 : (regs .x11 + 96#64).toNat = (regs .x11).toNat + 96 := toNat_add_ofNat (by omega)
    have n88 : (88#64 : Word).toNat = 88 := rfl
  · exact hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl)
      (by rw [← pro_get (m := m) (top := top) (ret := ret) (regs := regs) (by omega) (.inl (by rw [e96]; omega))];
          exact hc)
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hB0 zeroR (.inl rfl)
  · rw [e8, n88]; omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [n88, o264] at h1
    rw [n88, e8] at h2
    omega
  · right
    rw [n88, o264]
    refine ⟨.inr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · unfold OffStack; rw [o272, o264]; omega
    · rw [inWindow_iff, e8]; omega
    · unfold OffStack; rw [o272, e8]; omega
  all_goals
    have htag : m.getMem (regs .x11) = 1#64 := by
      rw [← pro_get (m := m) (top := top) (ret := ret) (regs := regs) (by omega) (.inl ha.1)]; exact hc_1
    have hc1 : m1.code = m.code := by rw [hret1_19]; exact hB0.2.2.2
    obtain ⟨B1, E1, j1, e1, hJE, hE3⟩ := after_cp hpre_8 hpre_7 hlim hP hpre_2 htag hB0 hret1_14 rfl rfl
      (fun k hk => hret1_17 k hk) hret1_15 hc1
  · have hne : (m1.getMem (top + 18446744073709551352#64)).toNat ≠ (m1.getMem (top + 18446744073709551360#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [j1, e1] at hne
    refine hl1 ((m.getMem (regs .x11 + 16#64)).toNat - (m.getMem (regs .x11 + 8#64)).toNat - 1) _ _
      ⟨m1.getMem (top + 18446744073709551352#64), m1.getMem (top + 18446744073709551360#64),
        m1.getMem (top + 18446744073709551352#64) <<< 4 + m1.getMem (top + 18446744073709551352#64) <<< 3 +
          (top + 18446744073709551352#64) + 16#64, 0#64, 8#64, 0#64, _,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_,
        zeroR, .inl rfl, B1, E1, fun h => ?_⟩
    · rw [e1]; exact hE3
    · rw [j1, e1]; omega
    · rw [p0 (by rw [j1]; omega) (by omega), o264, j1]; omega
    · rw [← pro_get (m := m) (top := top) (ret := ret) (regs := regs) (by omega) (.inl (by rw [e96]; omega))]; exact h
  all_goals
    obtain ⟨B4, R4, F4⟩ := drop_ok hpre_8 hlim (fun _ h => h) B1 zeroR (.inl rfl) hret2_14 hret2_15
      (by rw [hret2_16]; exact hc1)
  · exact hfin _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4
  · exact hseg _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ B4 R4 F4
      (by rw [← pro_get (m := m) (top := top) (ret := ret) (regs := regs) (by omega) (.inl (by rw [e96]; omega))];
          exact hc)

end Rv64mc.Proof.Layout.SumChainT

/-- info: 'Rv64mc.Proof.Layout.SumChainT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumChainT.total
