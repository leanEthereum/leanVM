module

public import X86.Pilot.FmAddPushKit

/-!
# `leaf::Formula::add`: the push into an empty vector

From 105 with no terms, `wPz` skips the merge test (its other leaf is refuted by `flagZ`) and reaches the capacity
test (`capOk`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

/-- `pOk`'s facts. -/
theorem pOk_spec {S : SState} {len len5 : Sym} (h : pOk S len len5 = true) :
    S.reg .rbp = some len ∧ S.reg .r13 = some len5 ∧ S.reg .r12 = some (.load 0 64 8) ∧
      S.reg .r15 = some (.load 0 72 8) ∧ S.reg .rax = some (.load 1 8 8) ∧ S.reg .rbx = some (.reg .rbx) ∧
      S.reg .r14 = some (.reg .r14) ∧ S.reg .rsp = some (.ptr 0 16) ∧ S.mem = [] := by
  simp only [pOk, keepL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

variable [XHostV] [AllocModel]

/-- **A push into an empty vector**. -/
theorem pushZ {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre m) {t : Tm} {u : V}
    {st : MachineState} (hA : At105 k m t u st) (hz : lenAt st.data.dmem (vOf m) = 0) :
    Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st := by
  have hM := hA.mid
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hbm := frame_mapped hpre hM
  have hvm := hdr_mapped hpre hM
  have hbn := bNw hpre
  have hvN := hpre.vN
  have hvW := hpre.vW
  unfold NoWrap at hbn hvN
  unfold Apart at hvW
  let E := Env.ofMachine st.data [(B m, 224), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hw0 : word st.data.dmem (vOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold lenAt at hz
    rw [hz]
    rfl
  have hm : Match E SPz st.data := by
    have h0 : Match E (init [224, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withKnownBytes fun i hi => ?_
    · rw [Env.base_eq (b := B m) (n := 224) rfl, ofInt_natLit]
      exact hA.r15
    · rw [Env.base_eq (b := vOf m) (n := 24) rfl, ofInt_natLit, add_ofNat_zero]
      exact hA.rbx
    · rw [Env.base_eq (b := vOf m) (n := 24) rfl]
      show st.data.dmem.get? _ = _
      have e := byteOf_word (hvm.shift (o := 16) (n' := 8) (by decide)) hw0 (i := i) hi
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hvm (16 + i) (by omega))
      rw [hy]
      rw [← add_ofNat_add, hy, Option.getD_some] at e
      rw [e]
      simp [byteOf, Sym.eval]
  ok_split wPz_ok with hpo hr
  obtain ⟨pbp, p13, p12, p15, pax, pbx, p14, psp, pmem⟩ := pOk_spec hpo
  walk_leaves hp wPz hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf pmem
    have hL : ∀ o, o + 8 ≤ 224 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hbm ho
    have ht0 : ts0 m = [] := by
      have := hM.ents
      rw [hz] at this
      rw [← this]
      rfl
    refine capOk hp hc hpre ⟨hpc1, (reg_of hm1 psp).trans (eval_ptr rfl 16), ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [hd]; exact hA.words, hm1.df.trans hA.df, by rw [hd]; exact hA.kind, ?_, by rw [ht0]; rfl,
      by rw [hd]; exact hM⟩
    · rw [show reg st1.data .rbx = _ from reg_of hm1 pbx]; exact hA.rbx
    · rw [show reg st1.data .rbp = _ from reg_of hm1 pbp, hd, hz]; rfl
    · rw [show reg st1.data .r13 = _ from reg_of hm1 p13, hd, hz]; rfl
    · rw [show reg st1.data .r12 = _ from reg_of hm1 p12]
      show E.load 0 64 8 = _
      rw [hL 64 (by decide)]; exact hA.lo
    · rw [show reg st1.data .r15 = _ from reg_of hm1 p15]
      show E.load 0 72 8 = _
      rw [hL 72 (by decide)]; exact hA.hi
    · rw [show reg st1.data .rax = _ from reg_of hm1 pax, hd]
      exact load_eq (r := 1) rfl hvm (by decide)
    · rw [show reg st1.data .r14 = _ from reg_of hm1 p14, hd]; exact hA.tm
  · have h := hc1.1
    simp only at h
    rw [flagZ] at h
    exact absurd h (by decide)

end

end X86.Pilot.FmAdd
