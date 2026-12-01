module

public import X86.Pilot.ExecScalarsLinkStepF1

/-!
# `cpu::execute::execute_scalars`: writes to the chains' and edges' blocks only

`lk_slots`: `LK` through a change within a range of the chains' block and one of the edges' block (the chain's head
and tail, a last edge's next), the `Mem` the old one with its chains and edges read anew.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} {GR : GRep S}

theorem lk_slots {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} {st st1 : MachineState}
    (kk : LK GR m s a1 a2 a3 mw g st) {s1 s2 : BitVec 64} {n1 n2 : Nat}
    (hC : SameOutside st.data.dmem st1.data.dmem fun q => InRange s1 n1 q ∨ InRange s2 n2 q)
    (h1 : ∀ q, InRange s1 n1 q → InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).1
      (vblk st.data.dmem (at' (at' (Fr m) 272) 56) 8).2 q)
    (h2 : ∀ q, InRange s2 n2 q → InRange (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).1
      (vblk st.data.dmem (at' (at' (Fr m) 272) 80) 8).2 q)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf : st1.data.df = st.data.df) (hrsp : rspOf st1.data = rspOf st.data)
    (hr14 : reg st1.data .r14 = reg st.data .r14) :
    LK GR m s a1 a2 a3 { mw with
      chains := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) mw.nch
      edges := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) mw.ned } g st1 := by
  have bd := kk.bd
  have hs := bd.stk
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hdec : memOf st.data.dmem (at' (Fr m) 272) = mw := kk.dec.1
  have hch := List.mem_of_getElem? (mb_ch st.data.dmem (at' (Fr m) 272))
  have hed := List.mem_of_getElem? (mb_ed st.data.dmem (at' (Fr m) 272))
  -- a changed byte is in the chains' or the edges' block
  have hin : ∀ q, (InRange s1 n1 q ∨ InRange s2 n2 q) → ∃ i b, (memBlocks st.data.dmem (at' (Fr m) 272))[i]? =
      some b ∧ (i = lenAt st.data.dmem (at' (Fr m) 272) + 2 ∨ i = lenAt st.data.dmem (at' (Fr m) 272) + 3) ∧
      InRange b.1 b.2 q := fun q h => by
    rcases h with h | h
    · exact ⟨_, _, mb_ch _ _, .inl rfl, h1 q h⟩
    · exact ⟨_, _, mb_ed _ _, .inr rfl, h2 q h⟩
  have hout : ∀ {b : BitVec 64 × Nat} {i : Nat}, (memBlocks st.data.dmem (at' (Fr m) 272))[i]? = some b →
      i ≠ lenAt st.data.dmem (at' (Fr m) 272) + 2 → i ≠ lenAt st.data.dmem (at' (Fr m) 272) + 3 →
      ∀ q, InRange b.1 b.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun {b} {i} hb n2 n3 q hq =>
    hC _ fun h => by
      obtain ⟨i', b', hb', hi', hq'⟩ := hin q h
      exact mb_disj hI (by omega) hb hb' hq hq'
  have hwin : ∀ q, InRange (Wn m) nWn q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hC _ fun h => by
    obtain ⟨i', b', hb', -, hq'⟩ := hin q h
    exact (blk_out8 bd (List.mem_of_getElem? hb') hq').1 hq
  have hhdr : Agree st.data.dmem st1.data.dmem (at' (Fr m) 272) 144 := fun i hi => hC _ fun h => by
    obtain ⟨i', b', hb', -, hq'⟩ := hin _ h
    have hm := List.mem_of_getElem? hb'
    exact nin (hMC.hdr b' hm (ne0 hq')) (hI.own b' hm (ne0 hq')).2 hMC.hNw hq' (inRange_add hMC.hNw hi)
  have hreg : ∀ i < size, st1.data.dmem.get? (base + BitVec.ofNat 64 i) =
      st.data.dmem.get? (base + BitVec.ofNat 64 i) := fun i hi => hC _ fun h => by
    obtain ⟨i', b', hb', -, hq'⟩ := hin _ h
    exact (blk_out8 bd (List.mem_of_getElem? hb') hq').2 (inRange_add base_nw hi)
  have hl56 := len_eq hhdr (o := 56) (by decide)
  have hl80 := len_eq hhdr (o := 80) (by decide)
  have hW : WrIn st.data.dmem st1.data.dmem (at' (Fr m) 272) fun _ => False := by
    refine ⟨hI, hMC.hNw, hMC.hdr, hC.mono fun q hq => .inl ?_, fun _ h => h.elim, hk1,
      fun q => congrFun (AllocModel.live_congr hreg) q, ?_, ?_⟩
    · rcases hq with h | h
      · exact .inr (.inr (.inr (.inl (h1 q h))))
      · exact .inr (.inr (.inr (.inr (h2 q h))))
    · rw [hl56]; exact hI.chains.le
    · rw [hl80]; exact hI.edges.le
  have hpg : ∀ j' < lenAt st.data.dmem (at' (Fr m) 272),
      Agree st.data.dmem st1.data.dmem (pptr st.data.dmem (at' (Fr m) 272) j') 1572864 := fun j' hj' i hi => by
    have hb := mb_pg hj'
    refine hout hb (by omega) (by omega) _ ?_
    obtain ⟨-, -, -, pn, -, -, -⟩ := hI.pages.own j' hj'
    exact inRange_add pn hi
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = { mw with
      chains := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 56)) mw.nch
      edges := pairAt st1.data.dmem (ptrAt st.data.dmem (at' (at' (Fr m) 272) 80)) mw.ned } := by
    rw [hW.dec, cellW_keep hpg, hl56, hl80, ← hdec]
    rfl
  have hfr : ∀ o n, o + n ≤ 1744 → Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n := fun o n hon i hi =>
    hwin _ (fr_win hs hon hi)
  exact lk_wr kk hW hmem hdf hrsp (fun o ho => hfr o 8 (by
      simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (hfr 60 4 (by decide)) (hfr 80 16 (by decide)) hr14

end

end X86.Pilot.ExecScalarsLink
