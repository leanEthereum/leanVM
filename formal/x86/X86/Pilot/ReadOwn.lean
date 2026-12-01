module

public import X86.Pilot.ReadOwnH

/-!
# `cpu::execute::Mem::read` under `AtO`: the contract

`exitD`: the return after the store. `spec`: the entry through `at` (`stepA`), the walk from `cA` (`stepB`: the return,
or `cG` directly or through `grow_one`), the slot (`stepG`), the store and the return (`exitD`).
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

/-- **The return after the store**: the cell written, the reads pushed, the frame. -/
theorem exitD {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hD : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD (FD m) g st)
    (hm : Match (cD.envAt k g st.data) wD.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (cD.envAt k g st.data))) : Q m st' := by
  obtain ⟨⟨dA, hF⟩, h23⟩ := hD.p
  obtain ⟨e1, e2, e3, e4⟩ := AtO.exit hD hm hpc okD
  have hreg := cd_regs hD
  have R := hF.room
  have hb2 : (cD.regions g)[2]? = some (g 18, 21) := by rw [hreg]; rfl
  have hb3 : (cD.regions g)[3]? = some (g 23, 4) := by rw [hreg]; rfl
  have hsub : ∀ x ∈ cD.dirty ++ [(1, 120, 128), (3, 0, 4)], (x.1 < 3 ∧ x ∈ [(0, 0, 48), (1, 0, 24),
      (1, 104, 136), (1, 128, 136), (1, 120, 128), (2, 0, 21)]) ∨ x = (3, 0, 4) := by decide
  refine ⟨e1.trans (ret_eq hpre), e2, dA, hF.af.gr, hF.af.used, hF.af.uok, hF.af.lt, ?_, ?_, fun h => ?_,
    fun _ => ⟨?_, pushedD hpre hD hF h23 hm⟩, frame_post hpre e4 fun q ⟨x, hx, b, sz, hb, q1, q2⟩ => ?_,
    erase_saved e3⟩
  · show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ exD.1, ← hF.cell]
    exact hF.v0
  · show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ exD.2.1, ← hF.cell]
    exact hF.v1
  · rw [← hF.cell] at h
    exact absurd h hF.nw
  · rw [← hF.cell]
    have h := Store.match_wordN hm hD.wf (r := 2) (o := 20) (w := 1) (b := g 18) (sz' := 21)
      (by rw [exD.2.2.2.2.2.2]; rfl) hb2 (by decide) (by decide)
    rw [h, exD.2.2.2.2.2.1]
    show (cD.envAt k g st.data).load 2 20 1 = _
    exact (load_eqN (off := 20) (w := 1) hb2 (fun i hi => hD.wf.mapped 2 _ _ hb2 i hi) (by decide)).trans hF.sb
  · change (cD.regions g)[x.1]? = some (b, sz) at hb
    rcases hsub x hx with ⟨hx3, hx6⟩ | rfl
    · rw [hreg, List.getElem?_append_left (by simp [rgs]; omega)] at hb
      exact fr_rgs hpre hF.cell (hD.wf.noWrap 2 _ _ hb2) hx6 hb q1 q2
    · rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by simpa using q1) q2
      have hin := slot_in R i hi
      rw [← h23] at hin
      have h0 := (R.fr _ hin).1
      unfold m0' at h0
      rw [eraseM_get] at h0
      split at h0
      · rename_i hX
        exact .inr (.inr (.inr (.inl hX)))
      · exact .inr (.inr (.inr (.inr (.inl h0))))

/-- **`Mem::read`**: placed anywhere, given `at`'s and `grow_one`'s contracts. -/
theorem spec (hp : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine (stepA hp hat hpre).bind fun st ⟨g, hA⟩ => (stepB hp hgo hpre hA).bind fun st' h => ?_
  rcases h with hq | ⟨g', hG⟩
  · exact .done _ hq
  · refine (stepG hp hpre hG).bind fun st'' ⟨g'', hD⟩ => ?_
    exact AtO.walk hp hD wD (by walk_ret) ⟨fun st3 ⟨hm, _, hpc⟩ => .done _ (exitD hpre hD hm hpc), trivial⟩

end

end X86.Pilot.ReadOwn
