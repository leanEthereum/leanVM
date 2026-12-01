module

public import X86.Pilot.FvPHdKit
public import X86.Pilot.FvPHdWalks
public import X86.Pilot.FvPOutErr
public import X86.Pilot.FvPOut

/-!
# `leanvm_fv_prove`'s guest: the error at 1062

From 1062 (bytes left, or the count's check failed): the result's slot set (`s1062`), the instructions' buffer freed if
allocated (`s1068`), the hints' elements dropped (`s1071`), their buffer freed if allocated (`s1075`), the index 0 to
RAX (`s1100`): `Error::Guest` at 1102 (`errG`). The drops' order is not the cut's: `own_ops` makes the instructions'
buffer's `free` first, its block apart from the hints' bytes, their jump table and blocks.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHostV] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
theorem free_foot {d : MachineData} (a : BitVec 64) : (frP a).C.foot (vm m d (frP a)) = [(a, szOf d.dmem a)] := by
  show [(reg (vm m d (frP a)) .rdi, szOf (vm m d (frP a)).dmem (reg (vm m d (frP a)) .rdi))] = _
  rw [vm_rdi, vm_dmem]
  rfl

theorem d4_foot {d : MachineData} (a n : BitVec 64) :
    (d4P a n).C.foot (vm m d (d4P a n)) = (a, 32 * n.toNat) :: (Drop4.jtT, 128) :: Drop4.blks d.dmem a n.toNat := by
  show Drop4.foot (vm m d (d4P a n)) = _
  unfold Drop4.foot Drop4.N Drop4.blkM DropSeq.pM DropSeq.nM
  rw [vm_rdi, vm_rsi, vm_dmem]
  rfl

theorem d4_blk {d : MachineData} (a n : BitVec 64) :
    (d4P a n).C.blk (vm m d (d4P a n)) = Drop4.blks d.dmem a n.toNat := by
  show Drop4.blkM (vm m d (d4P a n)) = _
  unfold Drop4.blkM DropSeq.pM DropSeq.nM
  rw [vm_rdi, vm_rsi, vm_dmem]
  rfl

omit [XHostV] in
/-- A pending `free` before another: their blocks miss each other's bytes; distinct. -/
theorem free_free {d : MachineData} {a b : BitVec 64} (ha : PdOk K m d (frP a)) (hb : PdOk K m d (frP b))
    (h : PSep m d (frP a) (frP b)) : PSep m d (frP b) (frP a) := by
  have hfa := frP_facts ha
  have hfb := frP_facts hb
  have h1 := h.1 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) _
    (by rw [free_foot]; exact List.mem_singleton_self _)
  have h2 := h.2 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) _
    (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
  refine ⟨fun x hx y hy i hi => ?_, fun x hx y hy => ?_⟩
  · rw [FvPNode.free_blk] at hx
    rw [free_foot] at hy
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    exact notIn_symm hfa.1 hfb.1 h1 i hi
  · rw [FvPNode.free_blk] at hx hy
    simp only [List.mem_singleton] at hx hy
    subst hx hy
    exact fun e => h2 e.symm

/-- **The instructions' buffer's `free` first.** -/
theorem own_ops (hpre : Pre K Kn M m) {d : MachineData} {oc op hc hp hn : BitVec 64}
    (h : Own K m d (d4P hp hn :: optF hc hp ++ optF oc op)) (hv : VecAt d.dmem (fa m 6384) 32)
    (hcw : word d.dmem (fa m 6384) = hc) (hpw : ptrAt d.dmem (fa m 6384) = hp)
    (hlw : lenAt d.dmem (fa m 6384) = hn.toNat) :
    Own K m d (optF oc op ++ d4P hp hn :: optF hc hp) := by
  by_cases h0 : oc = 0
  · subst h0
    simpa [optF] using h
  rw [show optF oc op = [frP op] from (List.append_nil _).symm.trans (optF_ne op [] h0)] at h ⊢
  refine Own.cons_last (L := d4P hp hn :: optF hc hp) (by simpa using h) fun p hp' => ?_
  have hpo : PdOk K m d (frP op) := h.ok _ (by simp)
  have hfo := frP_facts hpo
  have hsd : ∀ q ∈ optF hc hp ++ [frP op], PSep m d (d4P hp hn) q := (List.pairwise_cons.mp h.sep).1
  have hsdo := hsd (frP op) (by simp)
  -- The hints' buffer's bytes are not in the instructions' block.
  have hbuf : hc ≠ 0 → ∀ i < szOf d.dmem hp, ¬InRange op (szOf d.dmem op) (hp + BitVec.ofNat 64 i) := by
    intro hc0
    rw [show optF hc hp = [frP hp] from (List.append_nil _).symm.trans (optF_ne hp [] hc0)] at h
    have hph : PdOk K m d (frP hp) := h.ok _ (by simp)
    have hs : PSep m d (frP hp) (frP op) := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp h.sep).2).1
      exact this _ (List.mem_singleton_self _)
    have := (free_free hph hpo hs).1 _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) _
      (by rw [free_foot]; exact List.mem_singleton_self _)
    exact this
  rcases List.mem_cons.mp hp' with rfl | hq
  · -- The hints' elements, the jump table, their blocks.
    have hq4 := (h.ok (d4P hp hn) (by simp)).q
    refine ⟨fun x hx y hy i hi => ?_, fun x hx y hy => ?_⟩
    · rw [FvPNode.free_blk] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [d4_foot] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · dsimp only at hi ⊢
        have hle := hv.le
        have hcap : capAt d.dmem (fa m 6384) = hc.toNat := by unfold capAt; rw [hcw]
        have hc0 : hc ≠ 0 := fun e => by rw [e] at hcap; rw [hcap, hlw] at hle; simp at hle; omega
        have hown := (hv.own (by rw [hcap]; exact fun e => hc0 (BitVec.eq_of_toNat_eq e))).2.1
        rw [hpw, hcap] at hown
        have hsz : szOf d.dmem hp = hc.toNat * 32 := by unfold szOf; rw [hown]; rfl
        rw [hcap, hlw] at hle
        exact hbuf hc0 i (by rw [hsz]; omega)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact NodeAggKit.notIn_new hfo.2 (jt4_data hpre.image i hi)
      · have hb := hsdo.1 y (by rw [d4_blk]; exact hy) _ (by rw [free_foot]; exact List.mem_singleton_self _)
        have hnw : NoWrap y.1 y.2 :=
          (hq4.core.own y (by rw [show Drop4.blkM _ = _ from d4_blk hp hn]; exact hy)).2.2.2.1
        exact notIn_symm hnw hfo.1 hb i hi
    · rw [FvPNode.free_blk] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact fun e => hsdo.2 y hy _ (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _) e.symm
  · -- The hints' buffer.
    have hc0 : hc ≠ 0 := fun e => by rw [e] at hq; simp [optF] at hq
    rw [show optF hc hp = [frP hp] from (List.append_nil _).symm.trans (optF_ne hp [] hc0)] at hq h
    simp only [List.mem_singleton] at hq
    subst hq
    have hph : PdOk K m d (frP hp) := h.ok _ (by simp)
    have hs : PSep m d (frP hp) (frP op) := by
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp h.sep).2).1
      exact this _ (List.mem_singleton_self _)
    exact free_free hph hpo hs

end

end

end X86.Pilot.FvPHd
