module

public import X86.Pilot.FmAddStore

/-!
# `leaf::Formula::add`: the merge (126)

`mergeOk`: at 126, the last term (at RCX) a `Prod` of the pushed term's pair; `wM` adds the weight into it and
returns (`mid_merge`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The merge**: the weight into the last term, the return. -/
theorem mergeOk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Tm} {u : V} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 126)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 16)
    (hn : lenAt st.data.dmem (vOf m) ≠ 0)
    (hcx : reg st.data .rcx = eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))
    (h12 : reg st.data .r12 = FieldPowers.lo u) (h15 : reg st.data .r15 = FieldPowers.hi u)
    (hw : WordsAt st.data.dmem (B m) (ws m)) (hdf : st.data.df = m.df) (hM : Mid m st.data.dmem 1 (ts0 m) (kv0 m))
    (hpu : pushT t u (ts0 m) = ents st.data.dmem (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) ++
      [((entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).1,
        (entAt st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1))).2 ^^^ u)]) :
    Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hle := hM.vec.le
  have hc : capAt st.data.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hc
  have hbm := frame_mapped hpre hM
  have hsm : Mapped st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) 40 :=
    o3.shift (by omega)
  have hbn := bNw hpre
  have hbW := hM.bW hc
  have o4' := o4
  unfold NoWrap at hbn o4'
  unfold Apart at hbW
  have hsl : (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)).toNat =
      (ptrAt st.data.dmem (vOf m)).toNat + 40 * (lenAt st.data.dmem (vOf m) - 1) := by
    unfold eA; exact toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(B m, 224),
    (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1), 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SM st.data := by
    have h0 : Match E (init [224, 40] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1)) (n := 40) rfl,
      ofInt_natLit, add_ofNat_zero]
    exact hcx
  ok_split wM_ok with msp mpo m24 m32 mww mr
  walk_leaves hp wM hwf hpc hm [] as st1 hm1 hc1 hpc1
  refine .done _ ?_
  obtain ⟨e1, e2, e3⟩ := exitR hw hbm hm1 msp mpo hpc1
  have hL : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 =
      word st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hsm ho
  have hS : ∀ o, o + 8 ≤ 40 → word st1.data.dmem
      (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) + BitVec.ofNat 64 o) =
      (loadSym wM.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 40) (by rw [mr]; rfl) rfl ho
  have hf : SameOutside st.data.dmem st1.data.dmem
      (InRange (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m) - 1) + BitVec.ofNat 64 24) 16) := by
    refine (frR hm1 hwf mww (r := 1) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => ?_
    simp only [List.mem_singleton] at hp
    subst hp
    simp only at h1 h2
    rw [inRange_add_iff (by omega)]
    omega
  have h24 := hS 24 (by decide)
  rw [m24] at h24
  have h32 := hS 32 (by decide)
  rw [m32] at h32
  have hmid := mid_merge (u := u) hpre hM hn hf (hm1.kept hwf) (by
      rw [h24]
      show BinOp.apply .xor .W64 (E.load 1 24 8) (reg st.data .r12) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL 24 (by decide), h12]) (by
      rw [h32]
      show BinOp.apply .xor .W64 (E.load 1 32 8) (reg st.data .r15) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL 32 (by decide), h15])
  rw [← hpu] at hmid
  exact ⟨e1, e2, hmid, e3, hmid.ko, hm1.df.trans hdf⟩

end

end X86.Pilot.FmAdd
