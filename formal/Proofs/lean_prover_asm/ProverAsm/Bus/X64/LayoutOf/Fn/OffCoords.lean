module

public import ProverAsm.Bus.X64.LayoutOf.Fn.OffStep
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Heavy

/-!
# `offset_coords`

`offTo`: the contract `OffTo` from the placed code of `offset_coords` and of its iterator's drop, by induction on the
height of the coordinates: the function calls itself on a `sum`'s. A call uses 176 bytes of stack for each level. It has
no stop of its own.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Off

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks SpecTo live_apart inRegions_append inRegions_perm inRegions_one
  inRegions_nil Same leafWord off_off)
open ProverX64V3Clmul.Witness (LayoutOffsetCoords.code)

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k n h base : Nat} {σ : RtState} {m : MachineData}
  {hb r0 h1 hc h2 : List Blk} {xs ys cs' : List Coord} {c : Coord} {g : Nat → BitVec 64} {st : MachineState}

/-- **A tag's jump.** -/
theorem jump_to {j i : Nat} {l : Label} {env : Env} {d : DataMem} (hp : Placed LayoutOffsetCoords.code k)
    (hf : FileAt layoutImage d) (hd : env.mem0 = d) (hb : env.base 3 = addrOf ".LJTI469_0") (hj : j < 6)
    (hl : [".LLayoutOffsetCoords_5", ".LLayoutOffsetCoords_6", ".LLayoutOffsetCoords_7", ".LLayoutOffsetCoords_3",
      ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_8"][j]? = some l)
    (hlab : LayoutOffsetCoords.code[i]? = some (.label l)) {st1 : MachineState}
    (hpc : Stop.Ok env k st1
      (.jmpAt (.bin .add .W64 (.label ".LJTI469_0") (.un (.sext .W32) .W64 (.load 3 (4 * j) 4))))) :
    st1.pc = Host.addrOf (k + i) := by
  have hm : (".LJTI469_0", [".LLayoutOffsetCoords_5", ".LLayoutOffsetCoords_6", ".LLayoutOffsetCoords_7",
      ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_3", ".LLayoutOffsetCoords_8"]) ∈ layoutImage.jumps :=
    List.mem_cons_self
  obtain ⟨v, hv, e⟩ := hf.jump _ hm j hj
  subst hd
  rw [← hb] at hv
  have h1 := ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (env := env) (r := 3) (off := 4 * j) (n := 4) (by decide) hv
    v.isLt
  have h2 : (Sym.eval env (.bin .add .W64 (.label ".LJTI469_0") (.un (.sext .W32) .W64 (.load 3 (4 * j) 4)))) =
      addrOf ".LJTI469_0" + v.signExtend 64 := by
    simp only [Sym.eval, h1]
    show BinOp.apply .add .W64 (addrOf ".LJTI469_0") (UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 v.toNat)) = _
    have h3 : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 v.toNat) = v.signExtend 64 := by
      have h4 : low .W32 (BitVec.ofNat 64 v.toNat) = v := by
        apply BitVec.eq_of_toNat_eq
        have := v.isLt
        show (BitVec.setWidth 32 (BitVec.ofNat 64 v.toNat)).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      simp only [UnOp.apply, h4]
      exact ext_W64 _
    rw [h3]
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [show st1.pc = _ from hpc, h2, e, ← hp.label hlab]
  have hl' := (List.getElem?_eq_some_iff.mp hl).2
  simp only at hl' ⊢
  rw [hl']
  rfl

/-- The heap at the result of `offset_coords`' own call: what its frame's words say. -/
theorem word_res {d : DataMem} {b x : BitVec 64} (h : UsizeAt d b x.toNat) : word d b = x := by
  rw [ProverAsm.Bus.X64.word_of_usizeAt h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The call on a `sum`'s coordinates.** -/
theorem call_step (hp : Placed LayoutOffsetCoords.code k) (C : (pm rt S σ m hb r0).Ok) (hS : Sc + 176 ≤ S)
    {hh : Nat} (hrec : OffTo Stp rt Sc hh) (hht : coordsHeight cs' ≤ hh) (hok : OffsOk base cs')
    (hbase : (reg m .rsi).toNat = base)
    (hI : ImageRead layoutImage σ S ((reg m .rdi, 24) :: (reg m .rdx, 24) :: hb) m)
    (hA : AtO (pm rt S σ m hb r0) k 5 [1] (arm 64 [(.rsi, .var 4)]) (fun _ ↦ hb)
      (ArmP base hb xs (.sum cs') ys h1 hc h2) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (pm rt S σ m hb r0) k 5 [1] c71 (fun _ ↦ hb)
      (fun g d ↦ OpenP base hb xs ys h1 hc h2 g d ∧ g 47 = off (g 40) 32 ∧
        WOk (offsetCoord base (.sum cs')) (g 48) (g 50) (g 51) (g 52) hc d) g' st1) ∨ Stp st1) st := by
  have hr : rsOk 176 5 (arm 64 [(.rsi, .var 4)]) = true := by decide +kernel
  have hb0 : ((arm 64 [(.rsi, .var 4)]).regions g)[0]? = some ((pm rt S σ m hb r0).base, 184) := hA.reg0 hr
  have hb5 : ((arm 64 [(.rsi, .var 4)]).regions g)[5]? = some (g 40, 32) := rfl
  obtain ⟨-, σ0, H0⟩ := hA.p
  obtain ⟨⟨e1, e2, e3, e4⟩, e47, eW⟩ := H0.box _ fun _ _ _ ↦ rfl
  obtain ⟨w0, w3, -⟩ := eW
  refine At2.walk hp hA (cuts := [38, 79]) (jt := J) w64 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have ebase : ((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 = (pm rt S σ m hb r0).base :=
    Env.base_eq (env := (arm 64 [(.rsi, .var 4)]).envAt k g st.data) hb0
  have rdi : reg st1.data .rdi = off (pm rt S σ m hb r0).base 104 := reg_ptr hm 104 rg64.1 ebase
  have rdx : reg st1.data .rdx = off (pm rt S σ m hb r0).base 80 := reg_ptr hm 80 rg64.2.2 ebase
  have rsi : reg st1.data .rsi = reg m .rsi := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rg64.2.1]
    exact hA.fixed.regs .rsi
  have hhd : HdrAt st1.data.dmem (reg st1.data .rdx) (g 42).toNat (g 43) cs'.length := by
    rw [rdx]
    refine ⟨leafWord (st := st) (v := .var 42) hm (List.all_eq_true.mp wd64 _ (by decide)) hb0, ?_, ?_⟩
    · rw [off_off]
      exact leafWord (st := st) (v := .var 43) hm (List.all_eq_true.mp wd64 _ (by decide)) hb0
    · rw [off_off, ← w3]
      exact leafWord (st := st) (v := .var 44) hm (List.all_eq_true.mp wd64 _ (by decide)) hb0
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s4' : (pm rt S σ m hb r0).base.toNat = (rspOf m).toNat - 176 := s4
  have s1' : S ≤ (rspOf m).toNat := s1
  have hne : ∀ o, o + 24 ≤ 176 → (off (pm rt S σ m hb r0).base o).toNat = (pm rt S σ m hb r0).base.toNat + o :=
      fun o ho ↦
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have hrest : hb.Perm (hc ++ (h1 ++ h2 ++ bufG g)) := by
    rw [e2]
    simp only [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have hslot : ∀ o, 8 ≤ o → o + 24 ≤ 176 → rspOf st1.data = (pm rt S σ m hb r0).base →
      NoWrap (off (pm rt S σ m hb r0).base o) 24 ∧ ∀ a, InRange (off (pm rt S σ m hb r0).base o) 24 a →
        (pm rt S σ m hb r0).Mine a ∧ ¬ scratchRet st1.data Sc a := fun o h8 ho hsp ↦
    C.slot_off hsp hS h8 ho (by decide)
  refine (AtO.callC (B := c71) (Stp := Stp) (Sc := Sc) (gv := hc) (rest := h1 ++ h2 ++ bufG g)
    (bl' := fun _ _ ↦ hb) (P' := fun came g d ↦ OpenP base hb xs ys h1 hc h2 g d ∧ g 47 = off (g 40) 32 ∧
      WOk (offsetCoord base (.sum cs')) (g 48) (g 50) (g 51) (g 52) hc d)
    C hA hm hpc (hrec base cs' hc) ok64 ck64 hS hrest (fun a ha ↦ ?_) (fun hsp b hb' ↦ ?_) ?_ (fun a ha ↦ ?_)
    (fun σ' H hsp ↦ ?_) fun σ' came d2 H hpost ↦ ?_).mono fun _ h ↦ h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
  · exact inRegions_append.mpr (.inr (e1.part (inRegions_one.mp ha)))
  · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · rw [rdi]
      obtain ⟨n1, n2⟩ := hslot 104 (by decide) (by decide) hsp
      exact ⟨Nat.succ_pos 23, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
    · rw [rdx]
      obtain ⟨n1, n2⟩ := hslot 80 (by decide) (by decide) hsp
      exact ⟨Nat.succ_pos 23, n1, fun a ha ↦ ⟨.inl (n2 a ha).1, (n2 a ha).2⟩⟩
  · simp only [objAt, List.map_cons, List.map_nil]
    refine List.pairwise_cons.mpr ⟨fun b hb' ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hb'
    subst hb'
    simp only [rdi, rdx]
    unfold Apart
    rw [hne 104 (by decide), hne 80 (by decide)]
    omega
  · rw [inRegions_one, rdi] at ha
    have hx : InRange (off (pm rt S σ m hb r0).base 104) 24 a := ha
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hne 104 (by decide)]; omega), hne 104 (by decide)] at hx
    refine ⟨_, List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩
    · show (pm rt S σ m hb r0).base.toNat + 104 ≤ a.toNat
      omega
    · show a.toNat < (pm rt S σ m hb r0).base.toNat + 128
      omega
  · obtain ⟨-, -, -, -, hbuf⟩ := H.box _ fun _ _ _ ↦ rfl
    refine ⟨⟨_, _, hhd, hbuf⟩, by rw [rsi]; exact hbase, hok, hht, ?_⟩
    refine H.image C hI hsp hS (fun a ha ↦ ?_) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · obtain ⟨b, hb', h⟩ := ha
      rw [List.mem_singleton.mp hb'] at h
      exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb', h⟩ := ha
      exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), h⟩
    · obtain ⟨b, hb', h⟩ := ha
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [rdi] at h
        exact .inl ((hslot 104 (by decide) (by decide) hsp).2 a h).1
      rcases List.mem_cons.mp hb' with rfl | hb'
      · rw [rdx] at h
        exact .inl ((hslot 80 (by decide) (by decide) hsp).2 a h).1
      · exact .inr ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inl ⟨b, hb', h⟩)))
  · obtain ⟨rfl, cap, p, hh1, hbuf⟩ := hpost
    refine ⟨hrest, fun hs d hd ↦ ?_⟩
    obtain ⟨hO, h47, hW⟩ := H.box _ fun _ _ _ ↦ rfl
    have hsrc : ∀ y, InRegions (h1 ++ h2 ++ bufG g) y → d2.dmem.get? y = st1.data.dmem.get? y := fun y hy ↦
      hs y hy fun ⟨q, hq, b, sz, hb', l1, l2⟩ ↦ by
        rw [List.mem_singleton] at hq
        subst hq
        rw [show ((arm 64 [(.rsi, .var 4)]).envAt k g st.data).regions[0]? = _ from hb0] at hb'
        cases hb'
        refine (C.mine (.inl ?_)).2.1 (H.block_byte ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inr hy)))).2.2.2
        refine (NativeRustcX64.Sym.inRange_iff ?_).mpr ?_
        · show (pm rt S σ m hb r0).base.toNat + 176 ≤ _
          omega
        · show (pm rt S σ m hb r0).base.toNat ≤ _ ∧ _ < (pm rt S σ m hb r0).base.toNat + 176
          simp only at l1 l2
          omega
    have hall : ∀ y, InRegions hb y → ¬ InRange (g 40) 32 y → d.get? y = d2.dmem.get? y := fun y hy hn ↦
      hd y hy fun h ↦ hn (inRegions_one.mp h)
    have hhp : ∀ y, InRegions (h1 ++ (came ++ h2)) y → ¬ InRange (g 40) 32 y := fun y hy ↦ heap_apart H hO.1 hO.2.1 hy
    refine ⟨hO.move (fun y hy hn ↦ (hall y ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inr hy))) hn).trans
      (hsrc y hy)) (fun y hy ↦ hhp y ?_), h47, ?_⟩
    · simp only [inRegions_append] at hy ⊢
      tauto
    · rw [rdi] at hh1
      obtain ⟨u1, u2, u3⟩ := hh1
      rw [off_off] at u2 u3
      have hcap : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt u1.1]
      have hlen : (BitVec.ofNat 64 (cs'.map (offsetCoord base)).length).toNat = (cs'.map (offsetCoord base)).length :=
          by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt u3.1]
      have v1 : word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 104) =
          BitVec.ofNat 64 cap := by
        rw [ebase]
        exact word_res (hcap.symm ▸ u1)
      have v2 : word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 112) = p := by
        rw [ebase]
        exact word_res u2
      have v3 : word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 120) =
          BitVec.ofNat 64 (cs'.map (offsetCoord base)).length := by
        rw [ebase]
        exact word_res (hlen.symm ▸ u3)
      have hW' : WOk (.sum (cs'.map (offsetCoord base))) (g 48) (BitVec.ofNat 64 cap) p
          (BitVec.ofNat 64 (cs'.map (offsetCoord base)).length) came d := by
        refine ⟨hW.1, hlen, ?_⟩
        rw [hcap]
        refine hbuf.move coordE_movable fun y hy ↦ hall y
            ((inRegions_perm hrest).mpr (inRegions_append.mpr (.inl hy))) ?_
        exact hhp y (by simp only [inRegions_append]; exact .inr (.inl hy))
      rw [offsetCoord]
      show WOk (.sum (cs'.map (offsetCoord base))) (g 48)
        (word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 104))
        (word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 112))
        (word d2.dmem (((arm 64 [(.rsi, .var 4)]).envAt k g st.data).base 0 + BitVec.ofNat 64 120)) came d
      rw [v1, v2, v3]
      exact hW'

end

end ProverAsm.Bus.X64.LayoutOf.Fn.Off
