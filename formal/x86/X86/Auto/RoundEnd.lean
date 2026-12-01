module

public import X86.Auto.RoundTail

/-!
# `Sumcheck::round`: `point`'s block as a heap range, the slot carved
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- **`point`'s block is apart from every other owned cell** at `d`: the stack's three pieces, `ps`, the `Sumcheck`,
the stream's block, `one`. -/
theorem blkApF {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : PSV d (ownF m d) (ro m) (psOf m) t ds)
    (h0 : capAt d (selfOf m) ≠ 0) :
    ∀ c ∈ [(W 760 m, stack + 656), (R 104 m, 104), (rspOf m, 32), (psOf m, 256), (selfOf m, 40), (oneP m, 24)] ++
      blkCells d (vS (psOf m)) 16, Apart (ptrAt d (selfOf m)) (capAt d (selfOf m) * 16) c.1 c.2 := by
  have hS := h.sep
  have hidx : (ownF m d ++ blkCells d (vS (psOf m)) 16)[5]? = some (ptrAt d (selfOf m), capAt d (selfOf m) * 16) := by
    rw [List.getElem?_append_left (by unfold ownF blkCells; simp [h0])]
    unfold ownF blkCells
    simp [h0]
  have hbo : (ptrAt d (selfOf m), capAt d (selfOf m) * 16) ∈ ownF m d ++ blkCells d (vS (psOf m)) 16 := by
    unfold ownF blkCells
    simp [h0]
  have hpos : 0 < capAt d (selfOf m) * 16 := by omega_only [h0]
  have key : ∀ y : Rng, (∃ j, (ownF m d ++ blkCells d (vS (psOf m)) 16)[j]? = some y ∧ j ≠ 5) → 0 < y.2 →
      Apart (ptrAt d (selfOf m)) (capAt d (selfOf m) * 16) y.1 y.2 := fun y ⟨j, hj, hne⟩ hy =>
    (hS.ap_own hidx hj (Ne.symm hne)).apart hpos hy
  have pre : ∀ j y, (ownF m d)[j]? = some y → (ownF m d ++ blkCells d (vS (psOf m)) 16)[j]? = some y := fun j y hj => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
    exact hj
  intro c hc'
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with (rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · exact key _ ⟨0, pre 0 _ rfl, by decide⟩ (by dsimp only; omega_only [])
  · exact key _ ⟨1, pre 1 _ rfl, by decide⟩ (by dsimp only; omega_only [])
  · exact key _ ⟨2, pre 2 _ rfl, by decide⟩ (by dsimp only; omega_only [])
  · exact key _ ⟨3, pre 3 _ rfl, by decide⟩ (by dsimp only; omega_only [])
  · exact key _ ⟨4, pre 4 _ rfl, by decide⟩ (by dsimp only; omega_only [])
  · exact ((hS.ro _ hbo (oneP m, 24) (by simp [ro])).apart hpos (by dsimp only; omega_only []))
  · unfold blkCells at hb
    split at hb
    · cases hb
    · rename_i hcs
      rw [List.mem_singleton] at hb
      subst hb
      have hlen : (ownF m d).length = 6 := by unfold ownF blkCells; simp [h0]
      refine key _ ⟨(ownF m d).length, ?_, by omega_only [hlen]⟩ (by dsimp only; omega_only [hcs])
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      unfold blkCells
      simp [hcs]

omit [XHostV] [AllocModel] in
theorem ev_shl4' [Labels] (env : Env) (x : Sym) (h : (x.eval env).toNat * 2 ^ 4 < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit 4)).eval env).toNat = (x.eval env).toNat * 2 ^ 4 := by
  rw [ev_bin, ev_lit, EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

def AtC10 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c10 (I9 m) g st

open Classical in
/-- **`point`'s block as a heap range** (`At2H.outToHeap`: its bytes leave the outer ranges). -/
theorem step8 (hv : PreV m) {st : MachineState} (hA : AtC9 k m st) : AtC10 k m st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  have hP := hA.p
  obtain ⟨h18, h24, h25, h33, h36, h37, hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩ := hP
  have hcap0 : capAt st.data.dmem (selfOf m) ≠ 0 := by omega_only [hlt]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own hcap0
  have hap := blkApF hps hcap0
  have hcapOk := hvec.capOk
  have e36 : (Sym.var 36).eval (c9.envAt k g st.data) = ptrAt st.data.dmem (selfOf m) := h36
  have e37 : ((Sym.bin .shl .W64 (.var 37) (.lit 4)).eval (c9.envAt k g st.data)).toNat =
      capAt st.data.dmem (selfOf m) * 16 := by
    rw [ev_shl4' _ _ (by
      show (g 37).toNat * 2 ^ 4 < 2 ^ 64
      rw [h37]
      show capAt st.data.dmem (selfOf m) * 2 ^ 4 < 2 ^ 64
      omega_only [hcapOk])]
    show (g 37).toNat * 2 ^ 4 = _
    rw [h37]
    show capAt st.data.dmem (selfOf m) * 2 ^ 4 = _
    omega_only []
  have hc : ({ c9 with heap := c9.heap ++ [(.var 36, .bin .shl .W64 (.var 37) (.lit 4))], hregs := [] } : Cut2H)
      = c10 := by
    rfl
  have hA' := At2H.outToHeap (P' := I9 m) hA (by decide) hJ.2 (e := (.var 36, .bin .shl .W64 (.var 37) (.lit 4)))
    (x := ptrAt st.data.dmem (selfOf m)) (l := capAt st.data.dmem (selfOf m) * 16) (by rw [e36, e37]) o4 o3
    (fun _ o ho => by
      simp only [OA, allocO, winBase_eq, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact (hap (W 760 m, stack + 656) (by simp)).mono (Nat.le_refl _) (by dsimp only; omega_only [])
      · exact o5)
    (fun y hy => nomatch hy) ?_ ⟨h18, h24, h25, h33, h36, h37, hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩
  · refine ⟨J.filter fun o => decide (Apart (ptrAt st.data.dmem (selfOf m)) (capAt st.data.dmem (selfOf m) * 16)
      o.1 o.2),
      ⟨fun o ho => hJ.1 o (List.mem_filter.mp ho).1, fun o ho => hJ.2 o (List.mem_filter.mp ho).1⟩, g, ?_⟩
    rw [hc] at hA'
    exact hA'
  · intro r b n hb
    have hrs : c9.rs = [(17, 120), (5, 40), (18, 24), (8, 24)] := rfl
    rw [Cut.regions_get, hrs] at hb
    have gg := geo hv
    have h0 := gg.h0
    have hw0 := gg.w0
    have hW := gg.hW
    have e17 : g 17 = rspOf m - BitVec.ofNat 64 112 := Fixed.frame (m0 := E0 m) hA.fixed
    have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
    have e8 : g 8 = oneP m := Fixed.r8 (m0 := E0 m) hA.fixed
    have hA1 := hap (W 760 m, stack + 656) (by simp)
    have hB1 := hap (R 104 m, 104) (by simp)
    have hC1 := hap (rspOf m, 32) (by simp)
    have e1 : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
    have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
    unfold Apart at hA1 hB1 hC1
    rcases r with _ | _ | _ | _ | r <;> simp at hb
    · obtain ⟨rfl, rfl⟩ := hb
      right; right
      show _ ∨ _
      have e : (g 17).toNat = (rspOf m).toNat - 112 := by rw [e17]; exact toNat_below (by omega_only [h0])
      dsimp only at hA1 hB1 hC1
      omega_only [hA1, hB1, hC1, e, e2, hW, h0, hw0, hcap0]
    · obtain ⟨rfl, rfl⟩ := hb
      right; right
      rw [e5]
      exact (hap (selfOf m, 40) (by simp)).symm
    · obtain ⟨rfl, rfl⟩ := hb
      right; right
      rw [h18]
      show _ ∨ _
      have e : (rspOf m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hw0])
      dsimp only at hC1
      omega_only [hC1, e, hw0]
    · obtain ⟨rfl, rfl⟩ := hb
      right; right
      rw [e8]
      exact (hap (oneP m, 24) (by simp)).symm

/-- At the store with the slot carved (cut 11): its address. -/
def I11 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I9 m g d ∧ g 38 = ptrAt d.dmem (selfOf m) + BitVec.ofNat 64 (16 * lenAt d.dmem (selfOf m))

def AtC11 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c11 (I11 m) g st

/-- **The slot carved**: element `len` of `point`'s block. -/
theorem step9 {st : MachineState} (hA : AtC10 k m st) : AtC11 k m st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  have hP := hA.p
  obtain ⟨h18, h24, h25, h33, h36, h37, hvec, hlen, hlt, hitems, hps, hmov, hv24, hv32⟩ := hP
  have hcap0 : capAt st.data.dmem (selfOf m) ≠ 0 := by omega_only [hlt]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own hcap0
  have hcapOk := hvec.capOk
  have e36 : (Sym.var 36).eval (c10.envAt k g st.data) = ptrAt st.data.dmem (selfOf m) := h36
  have e37 : ((Sym.bin .shl .W64 (.var 37) (.lit 4)).eval (c10.envAt k g st.data)).toNat =
      capAt st.data.dmem (selfOf m) * 16 := by
    rw [ev_shl4' _ _ (by
      show (g 37).toNat * 2 ^ 4 < 2 ^ 64
      rw [h37]
      show capAt st.data.dmem (selfOf m) * 2 ^ 4 < 2 ^ 64
      omega_only [hcapOk])]
    show (g 37).toNat * 2 ^ 4 = _
    rw [h37]
    show capAt st.data.dmem (selfOf m) * 2 ^ 4 = _
    omega_only []
  have hH : c10.H k g st.data = [(ptrAt st.data.dmem (selfOf m), capAt st.data.dmem (selfOf m) * 16)] := by
    show [((Sym.var 36).eval _, ((Sym.bin .shl .W64 (.var 37) (.lit 4)).eval _).toNat)] = _
    rw [e36, e37]
  have hX : carveG c10 c11 38 elX (c10.envAt k g st.data) 38 =
      ptrAt st.data.dmem (selfOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (selfOf m)) := by
    rw [show carveG c10 c11 38 elX (c10.envAt k g st.data) 38 = elX.eval (c10.envAt k g st.data) from
      At2H.g'_eq (σ0 := [(38, elX)]) (A := c10) (B := c11) (S := c10.toCut2.S) (by decide +kernel)]
    simp only [elX, ev_bin, ev_var, vars_envAt, ev_lit, BinOp.apply, low_W64, ext_W64]
    have hmul : (word m.dmem (selfOf m + BitVec.ofNat 64 16)) * 16#64 =
        BitVec.ofNat 64 (16 * lenAt m.dmem (selfOf m)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      unfold lenAt
      rw [Nat.mul_comm 16]
      rfl
    rw [h36, h33, hmul, hlen]
    rfl
  have kp : ∀ i, (infer [(38, elX)] [] c10.toCut c11.toCut c10.toCut2.S).lookup i = some (Sym.var i) →
      carveG c10 c11 38 elX (c10.envAt k g st.data) i = g i := fun i hi =>
    (At2H.g'_eq (σ0 := [(38, elX)]) (A := c10) (B := c11) (S := c10.toCut2.S) hi).trans (by rw [ev_var, vars_envAt])
  have kk : ∀ i, (infer [(38, elX)] [] c10.toCut c11.toCut c10.toCut2.S).lookup i = none →
      carveG c10 c11 38 elX (c10.envAt k g st.data) i = g i := fun i hi =>
    (At2H.g'_keep (σ0 := [(38, elX)]) (A := c10) (B := c11) (S := c10.toCut2.S) hi).trans (by rw [vars_envAt])
  refine ⟨J, hJ, _, At2H.carveH hA 38 16 0 elX okC (y := (ptrAt st.data.dmem (selfOf m),
    capAt st.data.dmem (selfOf m) * 16)) (by rw [hH]; rfl) ?_ ?_⟩
  · rw [hX]
    show Within _ _ _ _
    unfold Within
    have hlt' := hlt
    have o4' := o4
    unfold NoWrap at o4'
    rw [toNat_add_ofNat _ _ (by omega_only [o4', hlt'])]
    omega_only [o4', hlt']
  · refine ⟨⟨(kk 18 (by decide +kernel)).trans h18, (kp 24 (by decide +kernel)).trans h24,
      (kp 25 (by decide +kernel)).trans h25, (kp 33 (by decide +kernel)).trans h33,
      (kp 36 (by decide +kernel)).trans h36, (kk 37 (by decide +kernel)).trans h37, hvec, hlen, hlt, hitems, hps, hmov,
      hv24, hv32⟩, hX⟩

end

end

end X86.Auto.Rnd
