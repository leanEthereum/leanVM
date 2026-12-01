module

public import X86.Auto.HintCases
public import X86.Auto.BytesOpKit

/-!
# `Reader::hint`: the entry in a case

`entry`: the table's words and the record's tag known, the frame, the result, the reader, the record and the table the
cut's regions.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Code.F.Hint_ff2c07b7 X86.Pilot.IsaFrom
open X86.Auto.JumpHintDemo (tgts jtL jtOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

abbrev E (k : Nat) (m : MachineData) (t : Nat) : Env := (cE t).envAt k (entryG m 112 labs) m

omit [AllocModel] in
theorem regsE (t : Nat) : (E k m t).regions = [(F m, 120), (outP m, 40), (selfP m, 16), (wP m, 44), (jtT, 128)] :=
  rfl

omit [XHostV] [AllocModel] in
theorem wordN_of_u32' {o x : Nat} (h : u32At m.dmem (wP m) o = x) :
    wordN m.dmem (wP m + BitVec.ofNat 64 o) 4 = BitVec.ofNat 64 x := by
  rw [← h]
  unfold u32At
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem wfE (hpre : Pre m) (t : Nat) : (E k m t).WF := by
  refine Env.wf_of ?_ ?_ <;> rw [regsE]
  · exact ⟨⟨hpre.kMap, hpre.kNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.wMap, hpre.wNw⟩,
      ⟨hpre.jMap, hpre.jNw⟩, trivial⟩
  · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))) <;>
      intro e he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl | rfl
      · exact hpre.ko
      · exact hpre.ks
      · exact hpre.kw
      · exact hpre.kj
    · rcases he with rfl | rfl | rfl
      · exact hpre.so.symm
      · exact hpre.wo.symm
      · exact hpre.oj
    · rcases he with rfl | rfl
      · exact hpre.ws.symm
      · exact hpre.sj
    · subst he
      exact hpre.wj

theorem entry (hpre : Pre m) {t : Nat} (htag : t < 16 → u32At m.dmem (wP m) 4 = t) :
    At2H k m 112 [] (cE t) (fun _ _ => True) (entryG m 112 labs) ⟨m, Host.addrOf k⟩ := by
  have hwf := wfE (k := k) hpre t
  refine At2H.ofAt2 (At2.entry2 hwf ?_ (fun _ _ _ _ _ ho => nomatch ho) (fun _ ho => nomatch ho) trivial) rfl
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) List.Pairwise.nil
  intro w hw i hi
  simp only [tableWords, tagW, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨j, hj, rfl⟩ | hw
  · have hj' : j < 16 := by simpa [tgts] using hj
    show m.dmem.get? (jtT + BitVec.ofNat 64 (8 * j + i)) = some (byteOf (Labels.label (tgts.getD j "")).toBitVec i)
    rw [← addr_add]
    exact get_of_wordN (fun q hq => by rw [addr_add]; exact hpre.jMap _ (by omega)) (by decide)
      (hpre.jt j hj') hi
  · split at hw
    · rename_i ht
      rw [List.mem_singleton] at hw
      subst hw
      show m.dmem.get? (wP m + BitVec.ofNat 64 (4 + i)) = some (byteOf (BitVec.ofNat 64 t) i)
      rw [← addr_add]
      exact get_of_wordN (fun q hq => by rw [addr_add]; exact hpre.wMap _ (by omega)) (by decide)
        (wordN_of_u32' (htag ht)) hi
    · exact absurd hw List.not_mem_nil

end

end

end X86.Auto.Hint
