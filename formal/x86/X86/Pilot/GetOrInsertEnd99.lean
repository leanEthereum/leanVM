module

public import X86.Pilot.GetOrInsertEnd
public import X86.Pilot.GetOrInsertFinal

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash, no block to free

`cap = 0` (so `n = 0`): from 99, `w99` to the final `slot` call (`AtFin`), then `fin` (`end99`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **No block to free**: from 99 with the rehash's memory, the return. -/
theorem end99 {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 : MachineData} (hR : RC m Q (nOf m) d0)
    (hn : nOf m = 0) {st1 : MachineState} (hd : st1.data.dmem = d0.dmem) (hdf : st1.data.df = d0.df)
    (hsi : reg st1.data .rsi = Q) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 16)
    (hpc : st1.pc = Host.addrOf (k + 99)) : Eventually (stepX) (Ret m) st1 := by
  have N := nq_of hpre hR.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk1 : Kept m.dmem st1.data.dmem := hd ▸ hR.cf.kept
  have hwf := ER_wf hpre hk1 (ret := (Host.addrOf (k + 111)).toBitVec)
  have hm := ER_match hpre hsp (ret := (Host.addrOf (k + 111)).toBitVec)
  have hm0 := (stk hpre hk1 (b := G m) (n := 176) (by omega) (by omega)).1
  have hL : ∀ o, o + 8 ≤ 176 → (Sym.load 0 o 8).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) =
      word d0.dmem (G m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 0 o 8).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eq (r := 0) rfl hm0 ho, hd]
  have hL4 : (Sym.load 0 20 4).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = valOf m := by
    rw [show (Sym.load 0 20 4).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eqN (r := 0) rfl hm0 (by decide), hd, hR.w20]
  ok_split w99_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  walk_leaves hp w99 hwf hpc hm []
  have hf := frR hm' hwf a11 (r := 0) rfl rfl
  rw [hd] at hf
  have hk' : Kept d0.dmem st'.data.dmem := by
    have h := hm'.kept hwf
    rw [show (ER m st1.data (Host.addrOf (k + 111)).toBitVec).mem0 = d0.dmem from hd] at h
    exact h
  refine fin hp hsl hpre (atFin_of hpre hR (hf.mono fun q ⟨pr, hpr, h1, h2⟩ => ?_) (fun q _ hs => hk' q hs)
    (hm'.df.trans (hdf.trans hR.cf.df)) (fun p hp => ?_) ⟨?_, fun h => absurd hn h, fun q h1 _ => ?_⟩
    ((reg_of hm' a4).trans hsi) ((reg_of hm' a3).trans ((hL 24 (by decide)).trans hR.w24))
    ((reg_of hm' a2).trans ((hL 48 (by decide)).trans hR.w48))
    ((reg_of hm' a5).trans ((hL 48 (by decide)).trans hR.w48)) ((reg_of hm' a7).trans hsi)
    ((reg_of hm' a8).trans ((hL 24 (by decide)).trans hR.w24)) ((reg_of hm' a1).trans hL4)
    ((reg_of hm' a9).trans ((hL 40 (by decide)).trans hR.w40))
    ((reg_of hm' a10).trans ((hL 32 (by decide)).trans hR.w32)) ((reg_of hm' a6).trans (eval_ptr rfl 8))) hpc'
  · simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by dsimp only at h1; omega,
      by dsimp only at h2; omega⟩))
  · refine (hf.word fun b hb ⟨pr, hpr, h1, h2⟩ => ?_).trans (hR.cf.words p hp)
    have ho : 120 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · have hlv : ∀ q, live st'.data.dmem q = live d0.dmem q := live_eq hf fun b hb ⟨pr, hpr, h1, h2⟩ => by
      have kG := N.kG
      have bnw := N.bnw
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    rw [hlv]
    exact hR.adds.1
  · have hlv : ∀ q, live st'.data.dmem q = live d0.dmem q := live_eq hf fun b hb ⟨pr, hpr, h1, h2⟩ => by
      have kG := N.kG
      have bnw := N.bnw
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    rw [hlv]
    exact hR.adds.2 q h1

end

end

end X86.Pilot.GetOrInsert
