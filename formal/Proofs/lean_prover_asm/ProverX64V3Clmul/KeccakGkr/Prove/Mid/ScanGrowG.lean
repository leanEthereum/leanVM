module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanPushG
public import ProverAsm.Runtime.Word
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `Witness::prove`'s groups: `grow_one` (x86-64)

At the groups' loop (`c616`, `c684`), a full groups' `Vec` (`102 = 100`) grows by
`RawVec<(usize, &[usize])>::grow_one(&groups.buf)` (RDI code `88`, `GrowOneSpecFor`): the new buffer
holds the old groups, its capacity `max (2 cap) 4`; the old buffer is given back.

- `groupsAt_moved`: the groups at a new address holding the old one's bytes;
- `scratchRet_of`: a range inside the call's stack;
- `grow_pre`: `grow_one`'s precondition at the leaf;
- `grow_step`: the call, to `c632` (`c699`) with `PGp`, or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr Disjoint stackRegion NotOwned InRegions
  BlocksLive Moved)
open ProverAsm.Statement.RawVec (RawVecAt GrowOnePreFor GrowOnePostFor GrowOneSpecFor)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Model.KeccakGkr (grpSize grpSize_le)

public section

/-- A `usize` at a new address holding the old one's bytes. -/
theorem usizeAt_moved {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hag : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    UsizeAt d' a' n :=
  ⟨h.1, fun i hi ↦ (hag i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)).trans (h.2 i hi)⟩

/-- **The groups at a new address** whose first `24 · |gs|` bytes are the old ones', the slices
kept. -/
theorem groupsAt_moved {d d' : DataMem} {a a' : BitVec 64} {gs : List (Nat × List Nat)}
    {sb : Nat → BitVec 64} {len : Nat → Nat} (h : GroupsAt d a gs sb len)
    (hcp : ∀ i < 24 * gs.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hs : ∀ i (hi : i < gs.length), AgreeOn d d' (sb gs[i].1) (8 * len gs[i].1))
    (hw : a'.toNat + 24 * gs.length ≤ 2 ^ 64) : GroupsAt d' a' gs sb len := by
  have hm : ∀ o, o + 8 ≤ 24 * gs.length → ∀ i < 8,
      d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc a, ← BitVec.ofNat_add]
    exact hcp _ (by omega)
  refine ⟨hw, fun i hi ↦ ?_⟩
  obtain ⟨sp, o, hsp, ho, g0, g1, g2, g3⟩ := h.2 i hi
  refine ⟨sp, o, hsp, ho, usizeAt_moved g0 (hm _ (by omega)), usizeAt_moved g1 (hm _ (by omega)),
    usizeAt_moved g2 (hm _ (by omega)), usizesAt_keep g3 ?_⟩
  rw [hsp]
  exact (hs i hi).sub (by omega)

theorem foldl_erase_sub {x : Region} : ∀ {ob l : List Region}, x ∈ ob.foldl List.erase l → x ∈ l
  | [], _, h => h
  | _ :: _, _, h => List.mem_of_mem_erase (foldl_erase_sub h)

theorem foldl_erase_mem {l : List Region} {x : Region} {ob : List Region} (hl : ob.length ≤ 1)
    (hx : x ∈ l) (hxo : x ∉ ob) : x ∈ ob.foldl List.erase l := by
  match ob, hl with
  | [], _ => exact hx
  | [b], _ =>
    simp only [List.foldl_cons, List.foldl_nil]
    exact (List.mem_erase_of_ne fun h ↦ hxo (by rw [h]; exact List.mem_singleton_self _)).mpr hx

end

public section

variable [Kraken.Labels] {c : Call}

/-- **A range inside the call's stack** (from `lo`, `n + 8` bytes). -/
theorem scratchRet_of (he : Entry c) {x p : BitVec 64} {m : Nat} (hx1 : c.lo.toNat ≤ x.toNat)
    (hx2 : x.toNat + m ≤ c.lo.toNat + (c.n + 8)) (hp : InRange x m p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
  rw [he.stack_iff]
  omega

/-- The groups' `Vec` (code `88`) from RDI. -/
theorem code88_toNat (he : Entry c) (o : Nat) (ho : o < 2016) :
    (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  exact toNat_add_ofNat _ _ (by omega)

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **`grow_one`'s call** from the groups' loop (`c616`, `c684`), the groups' `Vec` full: to `B`
(`c632`, `c699`) with `PGp`, the new buffer holding the groups; or a stop. -/
theorem grow_step (he : Entry c)
    (hgo : GrowOneSpecFor ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S)
    {t : Nat} (ht : t < 2) {A B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A (PGl c t) g st (rtRel (RelC c))) (hE : OnEntry A)
    (hk100 : (⟨0, 104, 8, .var 100⟩ : Write) ∈ A.S.known)
    (hk101 : (⟨0, 112, 8, .var 101⟩ : Write) ∈ A.S.known)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverAsm.Runtime.X64.GrowOneKg.growOneSym B.i))
    (hWm : writesWithin S limMu = true)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : S.reg .rdi = some (.ptr 0 104))
    (hnw : ∀ t < 16, findWrite 0 (104 + t) S.mem = none) {r : Reg64}
    (hok : callOk2 (σgrow S r) [] [(0, 104, 100), (0, 112, 101)] A B 8 S lim0
      [cstk, (0, 104, 120)] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk, (0, 104, 120)]).all
      (covered (σgrow S r) (exOf [] [(0, 104, 100), (0, 112, 101)]) A B) = true)
    (hBrs : B.rs = rs0) (hBal : B.aliases = []) (hBbd : B.bounds = [alignFact 0 16])
    (hsz : ∀ n, g 71 = BitVec.ofNat 64 n → 0 < n → n < 2 ^ 64 →
      (regOf S .rbp).eval (A.envAt k g st.data) = BitVec.ofNat 64 (grpSize n) ∧
      (regOf S r).eval (A.envAt k g st.data) = BitVec.ofNat 64 (n - grpSize n))
    (hfull : g 102 = g 100) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH B (PGp c t) g' st2 (rtRel (RelC c)) ∧
        g' 71 = (regOf S r).eval (A.envAt k g st.data)) ∨ AtStop st2) st1 := by
  obtain ⟨hk, hp, j, gs, hgd, hj, h71⟩ := hA.p
  let env := A.envAt k g st.data
  have hA0 : A.rs[0]? = some (17, 2016) := by rw [hE.rs]; rfl
  have hb0 := region0 hA hA0
  obtain ⟨e1, e2, e3, e4, en, eS⟩ := he.rsp_toNat
  have hK1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hK1
  have hs1 := hm.sameOutside_within hA.wf hWm
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hrdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 104 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show env.base 0 + BitVec.ofInt 64 104 = _
    rw [Env.base_eq hb0]
    rfl
  have hdf1 : st1.data.df = false := hm.df.trans hk.k.df
  obtain ⟨hk1, hp1, hgd1⟩ := grp_write he hk hp hgd hK1 hs1 (fun p ↦ limMu_stack he hb0)
    (agree_muWalk he hb0 hs1) hdf1
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hk1.run
  set bl := scanBl c g (grpsBl g) with hbl
  -- The groups' `Vec` at code `88`, which the walk did not write.
  have hword : ∀ o v, (⟨0, o, 8, .var v⟩ : Write) ∈ A.S.known → 104 ≤ o → o + 8 ≤ 120 →
      WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (g v).toNat := fun o v hkn ho1 ho2 ↦ by
    refine ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun i hi ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 0 c.base 2016 hb0 (o + i) (by omega)]
    unfold memByte
    rw [show o + i = 104 + (o + i - 104) by omega, hnw _ (by omega),
      show 104 + (o + i - 104) = o + i by omega]
    have hkw := hA.m.known _ hkn i hi
    rw [Env.base_eq hb0] at hkw
    exact hkw
  let h : VecHdr := ⟨g 100, g 101⟩
  have hblk : h.block 24 = grpBl g := rfl
  have hgb : ∀ x ∈ grpBl g, x ∈ bl := fun x hx ↦ ex_scanBl _ (grpBl_sub_grps _ hx)
  have hlm : ∀ x ∈ grpBl g, x ∈ σc.live ∧ Mapped st1.data.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧
      x.2 < 2 ^ 63 := fun x hx ↦ by
    have hl := (hr.blocks x (hgb x hx)).1
    obtain ⟨hmap, hnw', -, h63⟩ := hr.frame.2.2.1.2.2 x hl
    exact ⟨hl, hmap, hnw', h63.1⟩
  have hc63 : 24 * (g 100).toNat < 2 ^ 63 := by
    by_cases h0 : g 100 = 0
    · rw [h0]; decide
    · exact (hlm _ (by rw [grpBl, capBl_of_ne h0]; exact List.mem_singleton_self _)).2.2.2
  have hrdiN : (c.base + BitVec.ofNat 64 104).toNat = c.base.toNat + 104 := code88_toNat he 104 (by decide)
  have hrdiS : ∀ p, InRange (c.base + BitVec.ofNat 64 104) 16 p → scratchRet c.m0 c.n p :=
    fun p hp ↦ scratchRet_of he (by rw [hrdiN]; omega) (by rw [hrdiN]; omega) hp
  have hstkN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 2000 - c.S := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, hrs1]; omega),
      BitVec.toNat_ofNat, hrs1, Nat.mod_eq_of_lt (by omega)]
  have hstkS : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) p →
      scratchRet c.m0 c.n p :=
    fun p hp ↦ scratchRet_of he (by rw [hstkN]; omega) (by rw [hstkN]; omega) hp
  have hgpos : ∀ x ∈ grpBl g, 0 < x.2 := fun x hx ↦ hpos x (hgb x hx)
  have hpre : GrowOnePreFor 24 c.rt c.S σc h st1.data := by
    refine ⟨hdf1, hr.rtPre he hr1, ?_, hc63, fun x hx ↦ ?_, ?_, fun p hp ho ↦ ?_,
      fun l hl i hi hin ↦ ?_⟩
    · rw [hrdi1]
      refine ⟨hword 104 100 hk100 (by decide) (by decide), ?_⟩
      rw [show c.base + BitVec.ofNat 64 104 + 8#64 = c.base + BitVec.ofNat 64 112 by
        rw [BitVec.add_assoc]; rfl]
      exact hword 112 101 hk101 (by decide) (by decide)
    · obtain ⟨hl, hmap, hnw', -⟩ := hlm x hx
      exact ⟨hl, hmap, hnw'⟩
    · rw [hrdi1, hblk]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · show _ + _ ≤ _; rw [hrdiN]; omega
        · show _ + _ ≤ _; unfold stackRegion; rw [hstkN]; omega
        · exact (hlm x hx).2.2.1
      · refine List.Pairwise.cons (fun x hx ↦ ?_) (List.Pairwise.cons (fun x hx ↦ ?_) ?_)
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · unfold stackRegion Apart
            rw [hrdiN, hstkN]
            omega
          · refine apart_of_bytes (show 0 < 16 by decide) (hgpos x hx) fun i hi hin ↦ ?_
            exact he.block_not_stack hr (hgb x hx) (inRange_of_lt _ hi) (hrdiS _ hin)
        · refine apart_of_bytes (show 0 < c.S + 8 by omega) (hgpos x hx) fun i hi hin ↦ ?_
          exact he.block_not_stack hr (hgb x hx) (inRange_of_lt _ hi) (hstkS _ hin)
        · unfold grpBl capBl
          split
          · exact List.Pairwise.nil
          · exact List.pairwise_singleton _ _
    · obtain ⟨x, hx, hin⟩ := hp
      rw [List.mem_singleton] at hx
      subst hx
      rw [hrdi1] at hin
      exact (he.born_off (hr.born (.inl ho))).1 (hrdiS _ hin)
    · rw [hrdi1] at hin
      exact he.rt.2.2.2.2.2 l hl i hi (hrdiS _ hin)
  -- The scans' blocks: those kept, then the groups' buffer.
  set keep := keptBl c g ++ (g 61, 24 * (g 60).toNat) :: (tblBl g 0 ++ tblBl g 1) with hkeepDef
  have hbl_eq : bl = keep ++ grpBl g := scanBl_grps
  have hkb : ∀ x ∈ keep, x ∈ bl := fun x hx ↦ by rw [hbl_eq]; exact List.mem_append_left _ hx
  have hko : ∀ x ∈ keep, x ∉ grpBl g := fun x hx hx' ↦ by
    have hap := grp_apart hdj x hx x hx'
    have := hpos x (hkb x hx)
    unfold Apart at hap
    omega
  have hgl : (grpBl g).length ≤ 1 := by unfold grpBl capBl; split <;> simp
  refine (At2.callS (Stp := AtStop) (B := B) (P' := PGp c t) (H' := NoH) hA hm hpc
    (hgo σc h) hpre rfl (σ := σgrow S r) (res := []) (resM := [(0, 104, 100), (0, 112, 101)])
    (p := 8) (lim := lim0) (clim := [cstk, (0, 104, 120)]) (cp := []) (Rc := RcOf c env) hok
    fun st2 hpost ↦ ?_).mono fun st2 h ↦
      h.elim (fun h ↦ .inl ⟨_, h, by simp [gC, σgrow, sv]⟩) .inr
  obtain ⟨σ2, h', hrp, hraw2, hcap2, -, -, hbl2, hbytes, hlv, hmv, hno2, -, -, hdf2⟩ := hpost
  have hf := Frame.of_postRel hrp fun _ h ↦ .inr h
  set g' := gC (σgrow S r) [] [(0, 104, 100), (0, 112, 101)] env st2.data with hg'
  have hkeepG : ∀ i, i ≠ 71 → i ≠ 73 → i ≠ 100 → i ≠ 101 → g' i = g i := fun i h1 h2 h3 h4 ↦
    gC_keep (fun q hq ↦ by
        simp only [σgrow, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simpa using Ne.symm (by assumption))
      (fun q hq ↦ by cases hq) fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simpa using Ne.symm (by assumption)
  have hg100 : g' 100 = h'.cap := by
    show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 104) = _
    rw [Env.base_eq hb0, ← hrdi1, word_of_wordAt hraw2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hg101 : g' 101 = h'.ptr := by
    show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 112) = _
    rw [Env.base_eq hb0, show c.base + BitVec.ofNat 64 112 = reg st1.data .rdi + 8#64 by
      rw [hrdi1, BitVec.add_assoc]; rfl, word_of_wordAt hraw2.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hg73 : g' 73 = (regOf S .rbp).eval env := by simp [hg', gC, σgrow, sv, List.lookup]
  have hg71 : g' 71 = (regOf S r).eval env := by simp [hg', gC, σgrow, sv, List.lookup]
  have hcapN : h'.cap.toNat = max (2 * (g 100).toNat) 4 := hcap2
  have hcap0 : h'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapN; simp at hcapN; omega
  have hnbE : h'.block 24 = [(h'.ptr, 24 * h'.cap.toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› hcap0
    · rfl
  have hgrp' : grpBl g' = h'.block 24 := by
    simp only [grpBl, capBl, hg100, hg101, VecHdr.block]
  -- The run after the call: the new buffer in place of the old.
  have hG : ∀ p, (InRange (reg st1.data .rdi) 16 p ∨ InRegions (h.block 24) p) →
      (scratchRet c.m0 c.n p ∧ ¬σ2.own p ∧ (st2.data.dmem.get? p).isSome) ∨ ∃ x ∈ grpBl g, InRange x.1 x.2 p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact .inl ⟨hrdiS _ (hrdi1 ▸ hp), hno2 p ⟨_, List.mem_singleton_self _, hp⟩, by
        -- the header's two words are there after the call
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        by_cases h8 : i < 8
        · exact hraw2.1.1 i h8
        · have h := hraw2.2.1 (i - 8) (by omega)
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, show 8 + (i - 8) = i by omega] at h
          exact h⟩
    · exact .inr hp
  have hGr : ∀ q, InRegions (h.block 24) q → c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q := fun q hq ↦ by
    obtain ⟨x, hx, hin⟩ : ∃ x ∈ grpBl g, InRange x.1 x.2 q := hq
    exact (hr.blocks x (hgb x hx)).2 q hin
  have hlive : ∀ x ∈ σc.live, x ∉ grpBl g → x ∈ σ2.live := fun x hx hxo ↦ by
    rw [hlv]
    exact List.mem_append_right _ (foldl_erase_mem hgl hx hxo)
  have hnb : ∀ x ∈ h'.block 24, x ∈ σ2.live ∧ (x ∈ grpBl g ∨ ∀ p, InRange x.1 x.2 p →
      σc.own p ∨ (st1.data.dmem.get? p).isNone ∨ ∃ y ∈ grpBl g, InRange y.1 y.2 p) :=
    fun x hx ↦ ⟨(hbl2 x hx).1, by
      rcases hmv with he' | hh
      · rw [he'] at hx; exact .inl hx
      · refine .inr fun p hp ↦ ?_
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact ((hh x hx).2.2 i hi).1⟩
  have hr2 := hr.replace he hr1 hpos hgb hf hG hlive hnb fun x hx ↦ by
    rw [hlv] at hx
    exact (List.mem_append.mp hx).elim .inr fun hx ↦ .inl (foldl_erase_sub hx)
  have hfilt : bl.filter (fun x ↦ decide (x ∉ grpBl g)) = keep := by
    rw [hbl_eq, List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ by simpa using hko x hx),
      List.filter_eq_nil_iff.mpr (fun x hx ↦ by simpa using hx), List.append_nil]
  have hrepl : replBl bl (grpBl g) (h'.block 24) = h'.block 24 ++ keep := by
    simp only [replBl, hfilt]
  have hnbpos : ∀ x ∈ h'.block 24, 0 < x.2 := fun x hx ↦ by
    rw [hnbE, List.mem_singleton] at hx
    subst hx
    show 0 < 24 * h'.cap.toNat
    omega
  have hdj2 := replace_disj hr hdj hpos hgb (fun x hx ↦ ⟨hnbpos x hx, (hnb x hx).2⟩)
    (by rw [hnbE]; exact List.pairwise_singleton _ _)
  rw [hrepl] at hr2 hdj2
  have hrun2 : MidRun c (keep ++ h'.block 24) st2.data :=
    MidRun.perm1 ⟨⟨lines, σ2, hr2⟩, fun x hx ↦ (List.mem_append.mp hx).elim (hnbpos x)
      fun hx ↦ hpos x (hkb x hx), hdj2⟩ List.perm_append_comm
  -- The blocks kept and the first claim's `mu`, across the call.
  have hag : AgreeBl keep st1.data.dmem st2.data.dmem :=
    (hr.mono hkb).agree_frame hf fun b hb p hp ↦ ⟨fun hw ↦
      he.block_not_stack hr (hkb b hb) hp (he.scratch_call hr1 hw), fun hg ↦ by
        rcases hg with hg | ⟨y, hy, hiy⟩
        · exact he.block_not_stack hr (hkb b hb) hp (hrdiS _ (hrdi1 ▸ hg))
        · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart
            (apart_symm (grp_apart hdj b hb y hy)) (hr.blockNw (hgb y hy)) (hr.blockNw (hkb b hb))
            hp hiy⟩
  have hmu : AgreeOn st1.data.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    obtain ⟨e, hlt⟩ := mu_addr he hi
    have hst := he.frame_stack (i := 1576 + i) (by omega)
    have hpn : (c.base + BitVec.ofNat 64 (1576 + i)).toNat = c.base.toNat + (1576 + i) :=
      code88_toNat he _ (by omega)
    rw [e]
    refine hf.get_eq (fun ho ↦ (he.born_off (hr.born (.inl ho))).1 hst) (fun hs ↦ ?_)
      (fun hg ↦ ?_) (hk01.getRt (he.stack_not_rel hst) (he.stack_mapped hst))
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), hrs1, hpn] at hs
      omega
    · rcases hg with hg | ⟨y, hy, hiy⟩
      · rw [hrdi1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hrdiN]; omega), hrdiN, hpn] at hg
        omega
      · exact he.block_not_stack hr (hgb y hy) hiy hst
  -- The scans' facts after the call, at `g'`.
  have hsc : ScanK c (tblBl g 0 ++ tblBl g 1 ++ grpBl g') g st2.data := by
    refine ⟨hk1.k.keep (hag.of_sub fun b hb ↦ List.mem_append_left _ hb) hmu hdf2, ?_,
      sliceE_keepCap hk1.cw (by simpa using hk1.cwLen.2.1)
        (hag _ (List.mem_append_right _ List.mem_cons_self)), hk1.cwLen, hk1.bw, hk1.bwLen⟩
    have e : scanBl c g (tblBl g 0 ++ tblBl g 1 ++ h'.block 24) = keep ++ h'.block 24 := by
      rw [hkeepDef]; simp [scanBl, List.append_assoc]
    rw [hgrp', e]
    exact hrun2
  have e64 : ∀ i < 64, g' i = g i := fun i hi ↦ hkeepG i (by omega) (by omega) (by omega)
    (by omega)
  have eT : ∀ i ∈ [67, 70, 103, 104, 105, 106], g' i = g i := fun i hi ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact hkeepG i (by omega) (by omega) (by omega) (by omega)
  have hsb : slotsBuf g' = slotsBuf g := by
    funext k; simp only [slotsBuf, eT 103 (by simp), eT 105 (by simp)]
  have hgrps : grpsBl g' = tblBl g 0 ++ tblBl g 1 ++ grpBl g' := by
    simp only [grpsBl, tblBl_congr eT]
  have hpT : ∀ t' < 2, AgreeBl (tblBl g t') st1.data.dmem st2.data.dmem := fun t' ht' ↦
    hag.of_sub fun b hb ↦ by
      rcases (show t' = 0 ∨ t' = 1 by omega) with rfl | rfl <;> simp [hkeepDef, hb]
  -- The groups, moved to the new buffer.
  have hlen : (g 100).toNat = gs.length := by
    have hgs64 : gs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hgd1.cap (g 100).isLt
    rw [← hfull, hgd1.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgs64]
  have hgd' : GrpDone c t j gs g' st2.data := by
    refine ⟨hgd1.le, hgd1.split, ?_, (hkeepG 102 (by decide) (by decide) (by decide)
      (by decide)).trans hgd1.len, by rw [hg100, hcapN]; omega, by
        rw [hkeepG 72 (by decide) (by decide) (by decide) (by decide), hsb]; exact hgd1.start⟩
    rw [hg101, hsb]
    refine groupsAt_moved hgd1.grp (fun i hi ↦ ?_) (fun i _ ↦ slotsAgree
      (by rw [← tblBl_zero]; exact hpT 0 (by decide))
      (by rw [← tblBl_one]; exact hpT 1 (by decide)) (hp1 0 (by decide)).le
      (hp1 1 (by decide)).le _) ?_
    · have h0 : g 100 ≠ 0 := fun h0 ↦ by rw [h0] at hlen; simp at hlen; omega
      have hx := hlm _ (by rw [grpBl, capBl_of_ne h0]; exact List.mem_singleton_self _)
      have hmap := hx.2.1 i (by rw [hlen]; exact hi)
      have hb := hbytes i (by simp [NativeRustcX64.bytesOf]; rw [show h.cap = g 100 from rfl, hlen]; exact hi)
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
      rw [hb]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmap
      have hv' : st1.data.dmem[g 101 + BitVec.ofNat 64 i]? = some v := hv
      show some (st1.data.dmem[g 101 + BitVec.ofNat 64 i]?.getD 0) =
        st1.data.dmem[g 101 + BitVec.ofNat 64 i]?
      rw [hv']
      rfl
    · have := (hbl2 _ (by rw [hnbE]; exact List.mem_singleton_self _)).2.2
      unfold NoWrap at this
      simp only at this
      rw [hcapN] at this
      have : gs.length ≤ max (2 * (g 100).toNat) 4 := by omega
      omega
  -- The group's size and the slots left after it.
  have hn64 : (slotsM c t).length - j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.lt_of_le_of_lt (hp t ht).le (slotsCap g t).isLt)
  obtain ⟨h73, h71'⟩ := hsz _ h71 (by omega) hn64
  have hgs1 : grpSize ((slotsM c t).length - j) ≤ (slotsM c t).length - j := grpSize_le (by omega)
  -- What `grow_one` may write: the `RawVecInner` (code `104` to `120`) and the old buffer.
  have hWx : ∀ p, (InRange (reg st1.data .rdi) 16 p ∨ InRegions (h.block 24) p) →
      InLim env [cstk, (0, 104, 120)] p ∨ (∃ b ∈ bl, InRange b.1 b.2 p) ∨ Out c p ∨ Unm c.m0 p :=
    fun p hp ↦ by
      rcases hp with hp | ⟨x, hx, hin⟩
      · refine .inl ⟨(0, 104, 120), by simp, c.base, 2016, hb0, ?_⟩
        rw [hrdi1, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hrdiN]; omega), hrdiN] at hp
        show c.base.toNat + 104 ≤ p.toNat ∧ p.toNat < c.base.toNat + 120
        omega
      · exact .inr (.inl ⟨x, hgb x hx, hin⟩)
  refine ⟨callEff_rt he hA hA0 hr hr1 (clim := [cstk, (0, 104, 120)]) (by simp) hWx
      (fun p hp ↦ .inl (regByte he hA hE hp)) hrp.1.2 hrp.2.2.2.1 hrp.1.1 _ _
      (fun q hq ↦ by
        have hq' := hGr q hq
        exact ⟨hq', fun hin ↦ (born_out hq').elim (regByte he hA hE hin).1
          (not_unm_of_isSome (regByte he hA hE hin).2)⟩),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    cases hq
  · exact fresh2_none (by rw [hBrs, rs0_eq]; decide)
  · intro q hq
    rw [hBal] at hq
    cases hq
  rotate_left
  · intro a ha
    exact (covered_cov (gC_gok (σgrow S r) [] [(0, 104, 100), (0, 112, 101)] env st2.data) hcv
      (H' := NoH g') (fun a h ↦ h) a ha).elim .inl fun h ↦ .inr (.inl h)
  · refine ⟨by rw [hgrps]; exact hsc.congr e64, (hp1.keep hpT).congr eT, j, gs, hgd', hj, ?_,
      by rw [hg71, h71'], ?_⟩
    · rw [hg73, h73, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [hg100, hcapN]
      omega
  intro q hq
  rw [hBbd, List.mem_singleton] at hq
  subst hq
  refine align0 he ?_
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hBrs]
  show some (g' 17, 2016) = _
  rw [hkeepG 17 (by decide) (by decide) (by decide) (by decide), hA.fixed.base_eq]

end

end ProverX64V3Clmul.KeccakGkr.Prove
