module

public import X86.Pilot.Transpose64
public import X86.Cfg.SpecWKit

/-!
# `keccak_gkr::witness::transpose64`, every step's writes confined

The pilot's one walk over `wstep (Wt m)`, `Wt m` what its `Post` frames: the rows and the 96 bytes below RSP
(`wT_regs`' `writesWithin`, `covW`).
-/

namespace X86.Pilot.Transpose64

open X86.Sym X86.Code.F.Witness_transpose64_595313c2

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the rows, the pushes' and locals' bytes below RSP. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun p => InRange (aOf m) 512 p ∨ InRange (B m) 96 p

theorem covW {m : MachineData} (hpre : Pre m) {env : Env} (r0 : env.regions[0]? = some (aOf m, 512))
    (r1 : env.regions[1]? = some (B m, 104)) :
    ∀ p ∈ [(0, 0, 512), (1, 0, 96)], ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64,
      b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [r0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.aNw (by simp only at h1; omega) h2)
  · simp only [r1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (inRange_of_nat (hpre.kNw.mono (by omega)) (by simp only at h1; omega) h2)

theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hmapT : Mapped m.dmem tbl 48 := fun i hi => by
    rw [hpre.tAt i (by rw [maskBytes_length]; exact hi)]
    rfl
  let E := Env.ofMachine m [(aOf m, 512), (B m, 104), (tbl, 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.kMap, hpre.kNw⟩, ⟨hmapT, hpre.tNw⟩, trivial⟩
    (by simp [E, hpre.ak, hpre.aT, hpre.kt])
  have hm : Match E S0 m := by
    have h0 : Match E (init [512, 104, 48] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 96)] [(maskL, 2)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 96).trans (b_add m)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    exact h0.withKnownTable (r := 2) (by rw [Env.base_eq (b := tbl) (n := 48) rfl]; exact hpre.tAt) mask_ok
  have hok := wT_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  refine walk_thenW hp wT hwf (by walk_ret)
    ⟨written_cov hww (covW hpre rfl rfl), trivial⟩ rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 1 96 8).eval E) := hpc'
  have hf : SameOutside m.dmem st'.data.dmem (fun p => InRange (aOf m) 512 p ∨ InRange (B m) 96 p) :=
    (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      have a0 := hpre.aNw
      have k0 := hpre.kNw
      unfold NoWrap at a0 k0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hbq <;>
        obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
      · exact .inl ((inRange_iff a0).mpr ⟨by omega, by omega⟩)
      · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, fun i hi => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  · rw [hpc0, show (Sym.load 1 96 8).eval E = E.load 1 96 8 from rfl, load_eq (r := 1) rfl hpre.kMap (by decide),
      b_add]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 1) (sz := 104) rfl 104).trans ?_
    rw [← b_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hw := beq_iff_eq.mp (List.all_eq_true.mp wT_words i (List.mem_range.mpr hi))
    rw [hm'.word hwf (r := 0) (o := 8 * i) (sz := 512) (by rw [hr]; rfl) rfl (by omega), hw]
    have hmap := trans_map symOps bvOps (fun s => s.eval E) rfl (fun _ _ => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, low_W64, ext_W64])
      (fun _ _ => by simp only [symOps, bvOps, Sym.eval, BinOp.apply, low_W64, ext_W64])
      (fun a j hj => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low]
        rw [sc j hj, setW64]
        rfl)
      (fun a j hj => by
        simp only [symOps, bvOps, Sym.eval, BinOp.apply, ext_W64, shiftCount, shiftMask, low]
        rw [sc j hj, setW64])
      initS
    have hinit : initS.map (fun s => s.eval E) = words m := by
      unfold initS words
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have := List.mem_range.mp ht
      exact load_eq (r := 0) rfl hpre.aMap (by omega)
    rw [hinit] at hmap
    rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (trans symOps initS)[i]? <;> rfl


end

end

end X86.Pilot.Transpose64
