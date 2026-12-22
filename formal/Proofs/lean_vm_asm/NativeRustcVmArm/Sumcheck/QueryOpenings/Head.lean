module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Entry
public import NativeRustcVmArm.Sumcheck.QueryOpenings.Sort
public import NativeRustcVmArm.Sumcheck.QueryOpenings.Rows

/-! Read the selected root, sort the queries, and read the row descriptor. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeVm.Transcript (sortD)
open NativeRustcVm (Region WordAt WordsAt)

public section

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 d0 d : MachineData}
  {root : RootW} {k : Nat}

omit [Host] in
private theorem rowsStart (h : EntryAt a s Q m0 root d0) : RowsStart m0 root d0 :=
  ⟨congrArg UInt64.toBitVec h.x19, h.x21, h.x23, h.x24, h.x25, h.x27,
    congrArg UInt64.toBitVec h.x28, congrArg UInt64.toBitVec h.x29, h.digest⟩

private theorem sortFootprints (hpre : QueryOpeningsPre a s Q m0)
    (he : EntryAt a s Q m0 root d0) (hs : SortInv Q m0 d0 Q.size d) :
    BodyAt m0 d ∧ TStateAt d.dmem (transcript m0) a s ∧ RowsStart m0 root d := by
  have hm := pre_merkle hpre
  have ht := he.ts.footprint.1.2
  have ha := he.ts.footprint.2.1.2
  have hsub : 8 * queryCap ≤ merkleBytes := by decide
  have hf : (fb m0).toNat + frameBytes ≤ 2 ^ 64 := frame_no_wrap hpre
  have hmn : NoWrap (merkle m0) (8 * queryCap) := Nat.le_trans (Nat.add_le_add_left hsub _) hm.2.1
  have hRange : ∀ p, InRange (merkle m0) (8 * queryCap) p → InRange (merkle m0) merkleBytes p :=
    fun _ ↦ inRange_sub hm.2.1 le_rfl (Nat.add_le_add_left hsub _)
  have hapF : Apart (fb m0) frameBytes (merkle m0) (8 * queryCap) :=
    Apart.sub (apart_frame hm.2.2.2.2.1 hpre.1.2.1 frame_le).symm le_rfl (Nat.add_le_add_left hsub _)
  have hsepF : ∀ p, InRange (merkle m0) (8 * queryCap) p → ¬ InRange (fb m0) frameBytes p :=
    fun _ hm' hf' ↦ not_inRange_of_apart hapF hf hmn hf' hm'
  have keepWord : ∀ o (w : UInt64), o + 8 ≤ frameBytes →
      WordAt d0.dmem (off (fb m0) o) w → WordAt d.dmem (off (fb m0) o) w := by
    intro o w ho hw
    apply NativeRustcVm.BytesAt.of_sameOutside hw hs.same
    intro i hi hp
    apply hsepF _ hp
    have hi' : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off_self (by omega) (by omega)
  have hframe : Frame m0 frameBytes slots d := by
    refine ⟨?_, fun p hp ↦ keepWord p.1 _ (slots_le p hp) (he.body.frame.slot p hp),
      kept_trans he.body.frame.kept hs.kept, ?_⟩
    · rw [hs.sp, he.body.frame.sp]
    · intro r hr hn
      exfalso
      cases r <;> first
      | exact Bool.noConfusion (show false = true from hr)
      | exact Bool.noConfusion (show true = false from hn)
  refine ⟨⟨hframe, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [hs.same p (fun h ↦ hp (Or.inr (Or.inl (hRange _ h)))), he.body.same p hp]
  · refine he.ts.frame hs.kept (fun p h ↦ ⟨?_, ?_⟩) hs.same
    · exact not_inRange_of_apart hm.2.2.1 hm.2.1 ht (hRange _ h)
    · exact not_inRange_of_apart hm.2.2.2.1 hm.2.1 ha (hRange _ h)
  · have h19 : d.regs.X19 = d0.regs.X19 := hs.keep .X19 (by simp)
    have h21 : d.regs.X21 = d0.regs.X21 := hs.keep .X21 (by simp)
    have h23 : d.regs.X23 = d0.regs.X23 := hs.keep .X23 (by simp)
    have h24 : d.regs.X24 = d0.regs.X24 := hs.keep .X24 (by simp)
    have h25 : d.regs.X25 = d0.regs.X25 := hs.keep .X25 (by simp)
    have h27 : d.regs.X27 = d0.regs.X27 := hs.keep .X27 (by simp)
    have h28 : d.regs.X28 = d0.regs.X28 := hs.keep .X28 (by simp)
    have h29 : d.regs.X29 = d0.regs.X29 := hs.keep .X29 (by simp)
    have hd := rowsStart he
    refine ⟨h19 ▸ hd.x19, h21 ▸ hd.x21, h23 ▸ hd.x23, h24 ▸ hd.x24, h25 ▸ hd.x25,
      h27 ▸ hd.x27, h28 ▸ hd.x28, h29 ▸ hd.x29, ?_⟩
    apply NativeRustcVm.BytesAt.of_sameOutside hd.digest hs.same
    intro i hi hp
    apply hsepF _ hp
    change i < ([root.digest[3], root.digest[2], root.digest[1]].flatMap NativeRustcVm.wordBytes).length at hi
    rw [NativeRustcVm.length_wordsBytes] at hi
    change i < 24 at hi
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off_self (by change 8 + i < 208; omega) (by omega)

/-- The opening either rejects or reaches a row descriptor and the post-read transcript. -/
theorem head_spec (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0)
    (hins : ∀ ps, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TranscriptInsD.entryLabel) (InsDPre ps) (InsDPost ps))
    (reject : ∀ st, st.pc = Host.addrOf (k + b25Offset) → BodyAt m0 st.data →
      st.data.regs.X0.toBitVec = result m0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) st)
    (cont : ∀ root st sr rows, RowsReady a m0 root sr rows st.data →
      (st.pc = Host.addrOf (k + b15Offset) ∧ rows.positions.size ≠ 0 ∨
        st.pc = Host.addrOf (k + b18Offset) ∧ rows.positions.size = 0) →
      (queryOpenings m0.regs.X2.toNat Q).run s =
        (do let top ← climbLevels root.height (leavesOf rows)
            require (top.all (·.digest == root.digest)); pure rows).run sr →
      Eventually (step1 Host.exe) (Fin a s Q m0) st) :
    Eventually (step1 Host.exe) (Fin a s Q m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  refine entry_spec hp hpre (fun st hc hb hx hr ↦ reject st hc hb (congrArg UInt64.toBitVec hx) hr) ?_
  intro root st he hpc
  have hdata := hpre
  obtain ⟨_, _, _, _, _, hn, hcap, _⟩ := hdata
  have hps : (sortD Q.toList).length ≤ queryCap :=
    (NativeVm.Transcript.length_sortD _).trans (by simpa using hcap)
  rcases hpc with ⟨hc, hnonempty⟩ | ⟨hc, hempty⟩
  · have hx4 : st.data.regs.X4.toNat = Q.size := he.x4 ▸ hn.symm
    refine Eventually.bind (sort_spec hp hpre hins hc he.body (congrArg UInt64.toBitVec he.x19)
      he.qs he.x3 hx4 hnonempty) fun u ⟨hu, hcu⟩ ↦ ?_
    have hpref : sortedPrefix Q Q.size = sortD Q.toList := by
      rw [sortedPrefix, List.take_of_length_le (by simp)]
    obtain ⟨hb, ht, hstart⟩ := sortFootprints hpre he hu
    exact rows_spec hp hpre he.get he.row he.width (Or.inl ⟨hcu, hpref ▸ hu.x20⟩) hb ht
      ⟨hps, hpref ▸ hu.words⟩ hstart reject (cont root)
  · have hnil : Q.toList = [] := List.length_eq_zero_iff.mp (by simpa using hempty)
    have hz : (sortD Q.toList).length = 0 := by rw [hnil]; rfl
    have hwords : WordsAt st.data.dmem (merkle m0) (sortD Q.toList) := by
      rw [hnil]
      simp [sortD, NativeRustcVm.WordsAt, NativeRustcVm.BytesAt]
    exact rows_spec hp hpre he.get he.row he.width (Or.inr ⟨hc, hz⟩) he.body he.ts
      ⟨hps, hwords⟩ (rowsStart he) reject (cont root)

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
