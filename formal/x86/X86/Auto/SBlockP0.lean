module

public import X86.Auto.SBlockP1
public import X86.Auto.TailKit

/-!
# `Sequences::block`, the `Lanes` path: the entry and the row

`PreV0` (tag 0): `step0L` the dispatch (the other variants' leaves refuted), `step6` the `row` call, `cond8` the tails'
test as the binary computes it, `step7` the tails (`jmp memcpy`, `jmp memset` by `tailCp`, `tailSet` and `tailRet`: the
callee's return is the function's), `spec0`.
-/

namespace X86.Auto.SBlock

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Block_6b0bc3d6
open X86.Pilot.XmulXAt (T)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The `Lanes` variant. -/
structure PreV0 (m : MachineData) : Prop where
  v : PreV m
  t0 : tagN m = 0

/-- At the `Lanes` entry (`L4`): the frame written, `at` in ghost 18. -/
def I6 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Keep m g ∧ Wr m d.dmem
/-- Back from the row: `(rp, rl)` in ghosts 26, 27. -/
def I7 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  I6 m g d ∧ g 26 = rp m ∧ g 27 = BitVec.ofNat 64 (rl m)

theorem atEq (hpre : PreV m) : reg m .rcx * 64#64 = BitVec.ofNat 64 (atN m) := by
  apply BitVec.eq_of_toNat_eq
  have := hpre.hLt
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  show ((reg m .rcx).toNat * 64) % 2 ^ 64 = (64 * (reg m .rcx).toNat) % 2 ^ 64
  rw [Nat.mul_comm]

theorem tagE0 (hpre : PreV0 m) {x : BitVec 64} (e : x = sw m 0) : x = 0#64 := by
  have ht := hpre.t0
  unfold tagN at ht
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [ht]
  rfl

theorem step0L (hp : Placed code k) (hpre : PreV0 m) :
    Eventually stepX (fun st' => ∃ g, At2H k m 200 [] c6 (I6 m) g st') ⟨m, Host.addrOf k⟩ := by
  have hE := entryH (k := k) hpre.v
  have e0 : (Sym.load 1 0 8).eval (c1.envAt k (entryG m 200 []) m) = sw m 0 :=
    ev_load (b := selfP m) rfl (hpre.v.sep.map (selfP m, 32) (by simp [own])) (by decide)
  refine hE.walk hp w1 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c6 => (
      auto_toH hE c6 (I6 m) [I6, Keep] with named pre (
        have hW' : Wr m st'.data.dmem :=
          Wr.leaf (SameOutside.refl _ _) (At2H.leafFr hE rfl hm (by decide +kernel))
        have hat := atEq hpre.v)),
      c8 => (
      auto_no [e0]
      all_goals (first | exact hc.2 (tagE0 hpre e0) | exact hc (tagE0 hpre e0)))]) call (
    intro st1 hl
    have hz := hl.2.1.2.1
    conds hz [e0]
    exact (hz hpre.t0).elim)

omit [XHostV] [AllocModel] in
/-- The tail's test: `rax == 0 || at + 63 >= len` as the binary computes it in `DL`. -/
theorem cond8 (x y : BitVec 64) (p q : Prop) [Decidable p] [Decidable q] :
    CmpOp.eq.apply .W8 (BinOp.merge.apply .W8 (BinOp.merge.apply .W8 x (if p then 1#64 else 0#64))
      (BinOp.or.apply .W8 (BinOp.merge.apply .W8 x (if p then 1#64 else 0#64))
        (BinOp.merge.apply .W8 y (if q then 1#64 else 0#64)))) 1#64 = decide (p ∨ q) := by
  simp only [CmpOp.apply, BinOp.apply, low_ext, X86.Sym.Gf2.low8_replaceLow]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- A word of `self` a template loads, as the entry's memory. -/
theorem ldSelf (hpre : PreV m) {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m 200 [] A P g st) (hr : A.rs[1]? = some (5, 32)) (hW : Wr m st.data.dmem)
    {o : Nat} (ho : o + 8 ≤ 32) :
    (A.envAt k g st.data).load 1 o 8 = word m.dmem (selfP m + BitVec.ofNat 64 o) := by
  have hS := hpre.sep.kept hA.kept
  have hg : g 5 = selfP m := Fixed.rdi hA.fixed
  have h := At2H.ldOwnW (k := k) (c := A) (g := g) hS (x := selfP m) (l := 32) (by simp [own]) hr (off := 0)
    (by rw [hg]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) (by omega) ho
  have hs : SameOn m.dmem st.data.dmem (selfP m, 32) :=
    hpre.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
      (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hW 1
      (selfP m, 32) (by simp [own]) (by decide)
  rw [Nat.zero_add] at h
  exact h.trans (SameOn.word hs (hpre.sep.nw (selfP m, 32) (by simp [own])) (o := o) ho)

/-- **The row**: `(rp, rl)` in ghosts 26, 27. -/
theorem step6 (hp : Placed code k) (hpre : PreV0 m)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_47b037e3.sym) WhirRow8.Pre WhirRow8.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c6 (I6 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 200 [] c7 (I7 m) g' st') st := by
  obtain ⟨hK, hW⟩ := id hA.p
  refine hA.walk hp w6 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hrow ok67 (I7 m)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .rsp] with (W m)
    · have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 120 := hsp
      exact ⟨by rw [hsp']; exact mapP hpre.v hk (o := 120) (l := 8) (by omega),
        by rw [hsp']; exact nwP (nwW hpre.v) (o := 120) (l := 8) (by omega) (by omega)⟩
    · exact ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩
    · have hl := hpre.v.lLt
      have ht := hpre.t0
      have hg3 : g 3 = reg m .rdx := Fixed.rdx hA.fixed
      have hg4 : g 4 = reg m .rsi := Fixed.rsi hA.fixed
      have hcx' : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (rowL m) := by
        rw [hcx, hg3, hg4]
        apply BitVec.eq_of_toNat_eq
        have e : rowL m = jI m + 2 * mI m := by unfold rowL; simp [ht]
        rw [e] at hl
        rw [e, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_mul]
        show ((reg m .rdx).toNat + (reg m .rsi).toNat * 2 % 2 ^ 64) % 2 ^ 64 = (jI m + 2 * mI m) % 2 ^ 64
        unfold jI mI at *
        omega
      have hld : ∀ {o : Nat}, o + 8 ≤ 32 → (c6.envAt k g st.data).load 1 o 8 =
          word m.dmem (selfP m + BitVec.ofNat 64 o) := fun {o} ho => ldSelf hpre.v hA rfl hW ho
      have hrw := rowPostG hpre.v (by omega) hq (hdi.trans (hld (o := 16) (by decide)))
        (hsi.trans (hld (o := 24) (by decide))) (hdx.trans (hld (o := 8) (by decide))) hcx'
      have hW1 : Wr m st1.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
      unfold I7 I6 Keep
      auto_ghosts
      refine ⟨⟨hK, ?_⟩, hrw.1, hrw.2⟩
      rw [← hq.2.2.1] at hW1; exact hW1)

/-- The return address is kept by `Wr`. -/
theorem retKeep (hpre : PreV m) {d : DataMem} (hw : Wr m d) : word d (rspOf m) = word m.dmem (rspOf m) := by
  have hn := nwW hpre
  have hno : NoWrap (outP m) 512 := hpre.sep.nw (outP m, 512) (by simp [own])
  have hapo : Ap (W m, 208) (outP m, 512) := hpre.sep.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  have hrsp : rspOf m = W m + BitVec.ofNat 64 200 := by unfold W; rw [BitVec.sub_add_cancel]
  refine word_congr fun i hi => hw _ fun ⟨c, hc, hin⟩ => ?_
  have hW208 : In (W m, 208) (rspOf m + BitVec.ofNat 64 i) := by
    rw [hrsp, ← add_ofNat_add]
    show InRange (W m) 208 _
    unfold NoWrap at hn
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rcases List.mem_cons.mp hc with rfl | hc
  · unfold NoWrap at hn
    have h := (inRange_iff (x := W m) (n := 200) (by omega)).mp hin
    rw [hrsp, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
    omega
  · rw [List.mem_singleton.mp hc] at hin
    exact not_in_ap hapo hn hno hW208 hin

omit [XHostV] [AllocModel] in
theorem word_zero {d : DataMem} {x : BitVec 64} (h : ∀ i < 8, d.get? (x + BitVec.ofNat 64 i) = some 0) :
    word d x = 0 := by
  unfold word
  rw [loadInt_of_get? d x 8 (fun _ => 0) h]
  decide

omit [XHostV] [AllocModel] in
/-- Bytes all zero, as words. -/
theorem words_zero {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 :=
  word_zero fun i hi => by
    rw [← add_ofNat_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
    have hb := congrArg (fun l => l[o + i]?) h
    simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
      Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte, Option.some.injEq] at hb
    rw [hy, hb]

/-- **A tail's return**: the callee's return is the function's. -/
theorem tailRet (hpre : PreV m) {d : MachineData} {st' : MachineState} (hw : Wr m d.dmem) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = rspOf m) (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hdf : d.df = m.df)
    (hpc : st'.pc = X86.retOf d) (hrsp : rspOf st'.data = rspOf d + 8#64)
    (hsame : SameOutside d.dmem st'.data.dmem fun a => ∃ c ∈ [(outP m, 512), (rspOf d - BitVec.ofNat 64 40, 40)],
      In c a)
    (hsv : Saved d st'.data)
    (hout : ∀ i < 64, word st'.data.dmem (outP m + BitVec.ofNat 64 (8 * i)) = outV m i) : Ret m st' := by
  have hn := nwW hpre
  have hrsp' : rspOf m = W m + BitVec.ofNat 64 200 := by unfold W; rw [BitVec.sub_add_cancel]
  refine ⟨?_, ?_, ⟨⟨SameOutside.cells (F := [(W m, 200), (outP m, 512)]) hw hsame fun c hc => ?_,
    ⟨fun r hr => (hsv.1 r hr).trans (hcs r hr), hk.trans hsv.2.1, hsv.2.2.trans hdf⟩⟩, hout⟩⟩
  · rw [hpc]
    show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp, retKeep hpre hw]
  · rw [hrsp, hsp]
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(outP m, 512), by simp, wi_refl _, hpre.sep.nw (outP m, 512) (by simp [own])⟩
    · rw [List.mem_singleton.mp hc, hsp, hrsp', sub_off _ (by omega)]
      exact ⟨(W m, 200), by simp, wi_off ((nwW hpre).mono (by omega)) (o := 160) (l := 40) (by omega) (by omega),
        (nwW hpre).mono (by omega)⟩

theorem mapP' (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) {o l : Nat} (h : o + l ≤ 208) :
    Mapped d.dmem (W m + BitVec.ofNat 64 o) l := mapP hpre hk h

omit [XHostV] [AllocModel] in
theorem nwP208 {b : BitVec 64} {o l : Nat} (hnw : NoWrap b 208) (h : o + l ≤ 208) (hl : 0 < l) :
    NoWrap (b + BitVec.ofNat 64 o) l := nwP hnw h hl

omit [XHostV] [AllocModel] in
theorem wi_trans {a b c : Rng} (h1 : Wi a b) (h2 : Wi b c) : Wi a c := by
  have h1' := h1
  have h2' := h2
  unfold Wi Within at *
  omega

/-- The memory of the `Lanes` words is kept. -/
theorem keepW (hpre : PreV0 m) {d : DataMem} (hw : Wr m d) : SameOn m.dmem d (wP m, 8 * wN m) :=
  hpre.v.sep.keepOut (I := [0, 2]) (F := [(W m, 200), (outP m, 512)])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ (.cons ⟨_, rfl, wi_refl _⟩ .nil)) hw 3
    (wP m, 8 * wN m) (by simp [own, ro, shape, hpre.t0]) (by decide)

/-- **`memset` tail**: the block is zero. -/
theorem tailSet (hpre : PreV0 m) (hst : Spec (Labels.label "memset") Memset.Pre Memset.Post) {st1 : MachineState}
    (hpc : st1.pc = Labels.label "memset") (hk : Kept m.dmem st1.data.dmem) (hw : Wr m st1.data.dmem)
    (hsp : rspOf st1.data = rspOf m) (hcs : ∀ r, calleeSaved r = true → reg st1.data r = reg m r)
    (hdf : st1.data.df = m.df) (hdi : st1.data.regs.get64 .rdi = outP m) (hsi : st1.data.regs.get64 .rsi = 0#64)
    (hdx : st1.data.regs.get64 .rdx = 512#64) (hz : ¬ (atN m + 64 ≤ rl m)) : Eventually stepX (Ret m) st1 := by
  obtain ⟨d, pc⟩ := st1
  dsimp only at hpc hk hw hsp hcs hdf hdi hsi hdx
  subst hpc
  have hS := hpre.v.sep.kept hk
  have hdi' : reg d .rdi = outP m := hdi
  have hdx' : reg d .rdx = 512#64 := hdx
  have hsi' : reg d .rsi = 0#64 := hsi
  have hapo : Ap (W m, 208) (outP m, 512) := hpre.v.sep.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  have hrsp' : rspOf m = W m + BitVec.ofNat 64 200 := by unfold W; rw [BitVec.sub_add_cancel]
  have hzone : Memset.zone d = W m + BitVec.ofNat 64 160 := by
    unfold Memset.zone; rw [hsp, hrsp', sub_off _ (by omega)]
  have hdm : Mapped d.dmem (outP m) 512 := (hS.wIn (j := 2) ⟨_, rfl, wi_refl _⟩).1
  have hpre' : Memset.Pre d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped d.dmem (reg d .rdi) (reg d .rdx).toNat
      rw [hdi', hdx']; exact hdm
    · show NoWrap (reg d .rdi) (reg d .rdx).toNat
      rw [hdi', hdx']; exact hS.nw (outP m, 512) (by simp [own])
    · rw [hzone]; exact mapP' hpre.v hk (o := 160) (l := 48) (by omega)
    · rw [hzone]; exact nwP208 (nwW hpre.v) (o := 160) (l := 48) (by omega) (by omega)
    · show Apart (reg d .rdi) (reg d .rdx).toNat (Memset.zone d) 48
      rw [hdi', hdx', hzone]
      exact Or.symm ((ap_wi (wi_off (nwW hpre.v) (o := 160) (l := 48) (by omega) (by omega)) (wi_refl _) hapo).apart
        (by show 0 < 48; omega) (by show 0 < 512; omega))
    · rw [hsp]; exact hpre.v.al
    · exact hdf.trans hpre.v.df
  have hlen : Memset.len d = 512 := by unfold Memset.len; rw [hdx']; rfl
  have hdst : Memset.dst d = outP m := hdi
  have hbyte : Memset.byte d = 0 := by unfold Memset.byte; rw [hsi']; decide
  refine (hst d hpre').mono fun st' ⟨hpc', hrsp, hbytes, _hrax, hsame, hsv⟩ => ?_
  rw [hlen, hdst, hbyte] at hbytes
  rw [hdst, hlen] at hsame
  have hmap' : Mapped st'.data.dmem (outP m) 512 := hdm.of_kept hsv.2.1
  refine tailRet hpre.v hw hk hsp hcs hdf hpc' hrsp (hsame.mono fun a h => h.elim
    (fun h => ⟨(outP m, 512), by simp, h⟩) (fun h => ⟨(rspOf d - BitVec.ofNat 64 40, 40), by simp, h⟩)) hsv ?_
  intro i hi
  have := words_zero hbytes hmap' (o := 8 * i) (by omega)
  rw [this]
  unfold outV
  simp [hpre.t0, hz]

/-- The block of the row is inside the words. -/
theorem srcW (hpre : PreV0 m) (hat : atN m + 64 ≤ rl m) :
    Wi (rp m + BitVec.ofNat 64 (8 * atN m), 512) (wP m, 8 * wN m) ∧ NoWrap (rp m) (8 * rl m) := by
  have hrow := rowW hpre.v (by have := hpre.t0; omega) (by omega)
  have hnw : NoWrap (rp m) (8 * rl m) :=
    nowrap_within hrow (hpre.v.sep.nw (wP m, 8 * wN m) (by simp [own, ro, shape, hpre.t0]))
  exact ⟨wi_trans (wi_off hnw (o := 8 * atN m) (l := 512) (by omega) (by omega)) hrow, hnw⟩

/-- **`memcpy` tail**: the block is the row's. -/
theorem tailCp (hpre : PreV0 m) (hcp : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {st1 : MachineState}
    (hpc : st1.pc = Labels.label "memcpy") (hk : Kept m.dmem st1.data.dmem) (hw : Wr m st1.data.dmem)
    (hsp : rspOf st1.data = rspOf m) (hcs : ∀ r, calleeSaved r = true → reg st1.data r = reg m r)
    (hdf : st1.data.df = m.df) (hdi : st1.data.regs.get64 .rdi = outP m)
    (hsi : st1.data.regs.get64 .rsi = rp m + BitVec.ofNat 64 (8 * atN m))
    (hdx : st1.data.regs.get64 .rdx = 512#64) (hat : atN m + 64 ≤ rl m) : Eventually stepX (Ret m) st1 := by
  obtain ⟨d, pc⟩ := st1
  dsimp only at hpc hk hw hsp hcs hdf hdi hsi hdx
  subst hpc
  have hS := hpre.v.sep.kept hk
  have hdi' : reg d .rdi = outP m := hdi
  have hdx' : reg d .rdx = 512#64 := hdx
  have hsi' : reg d .rsi = rp m + BitVec.ofNat 64 (8 * atN m) := hsi
  have hapo : Ap (W m, 208) (outP m, 512) := hpre.v.sep.ap_own (i := 0) (j := 2) rfl rfl (by decide)
  have hrsp' : rspOf m = W m + BitVec.ofNat 64 200 := by unfold W; rw [BitVec.sub_add_cancel]
  have hzone : Memcpy.zone d = W m + BitVec.ofNat 64 160 := by
    unfold Memcpy.zone; rw [hsp, hrsp', sub_off _ (by omega)]
  obtain ⟨hsw, hnws⟩ := srcW hpre hat
  have hwcell : (own m ++ ro m)[3]? = some (wP m, 8 * wN m) := by simp [own, ro, shape, hpre.t0]
  have hwro : Ap (W m, 208) (wP m, 8 * wN m) :=
    hpre.v.sep.ro (W m, 208) (by simp [own]) (wP m, 8 * wN m) (by simp [ro, shape, hpre.t0])
  have hzW : Wi (W m + BitVec.ofNat 64 160, 48) (W m, 208) :=
    wi_off (nwW hpre.v) (o := 160) (l := 48) (by omega) (by omega)
  have hdm : Mapped d.dmem (outP m) 512 := (hS.wIn (j := 2) ⟨_, rfl, wi_refl _⟩).1
  have hsm : Mapped d.dmem (rp m + BitVec.ofNat 64 (8 * atN m)) 512 := (hS.wIn (j := 3) ⟨_, hwcell, hsw⟩).1
  have hpre' : Memcpy.Pre d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped d.dmem (reg d .rdi) (reg d .rdx).toNat
      rw [hdi', hdx']; exact hdm
    · show NoWrap (reg d .rdi) (reg d .rdx).toNat
      rw [hdi', hdx']; exact hS.nw (outP m, 512) (by simp [own])
    · show Mapped d.dmem (reg d .rsi) (reg d .rdx).toNat
      rw [hsi', hdx']; exact hsm
    · show NoWrap (reg d .rsi) (reg d .rdx).toNat
      rw [hsi', hdx']; exact (hS.wIn (j := 3) ⟨_, hwcell, hsw⟩).2.1
    · show Apart (reg d .rdi) (reg d .rdx).toNat (reg d .rsi) (reg d .rdx).toNat
      rw [hdi', hdx', hsi']
      exact (ap_wi (wi_refl (outP m, 512)) hsw (hpre.v.sep.ro (outP m, 512) (by simp [own]) (wP m, 8 * wN m)
        (by simp [ro, shape, hpre.t0]))).apart (by show 0 < 512; omega) (by show 0 < 512; omega)
    · rw [hzone]; exact mapP' hpre.v hk (o := 160) (l := 48) (by omega)
    · rw [hzone]; exact nwP208 (nwW hpre.v) (o := 160) (l := 48) (by omega) (by omega)
    · show Apart (reg d .rdi) (reg d .rdx).toNat (Memcpy.zone d) 48
      rw [hdi', hdx', hzone]
      exact Or.symm ((ap_wi hzW (wi_refl _) hapo).apart (by show 0 < 48; omega) (by show 0 < 512; omega))
    · show Apart (reg d .rsi) (reg d .rdx).toNat (Memcpy.zone d) 48
      rw [hsi', hdx', hzone]
      exact (ap_symm (ap_wi hzW hsw hwro)).apart (by show 0 < 512; omega) (by show 0 < 48; omega)
    · rw [hsp]; exact hpre.v.al
    · exact hdf.trans hpre.v.df
  have hlen : Memcpy.len d = 512 := by unfold Memcpy.len; rw [hdx']; rfl
  have hdst : Memcpy.dst d = outP m := hdi
  have hsrc : Memcpy.src d = rp m + BitVec.ofNat 64 (8 * atN m) := hsi
  refine (hcp d hpre').mono fun st' ⟨hpc', hrsp, hbytes, _hrax, hsame, hsv⟩ => ?_
  rw [hlen, hdst, hsrc] at hbytes
  rw [hdst, hlen] at hsame
  have hmap' : Mapped st'.data.dmem (outP m) 512 := hdm.of_kept hsv.2.1
  refine tailRet hpre.v hw hk hsp hcs hdf hpc' hrsp (hsame.mono fun a h => h.elim
    (fun h => ⟨(outP m, 512), by simp, h⟩) (fun h => ⟨(rspOf d - BitVec.ofNat 64 40, 40), by simp, h⟩)) hsv ?_
  intro i hi
  have h1 := word_of_bytesOf hbytes hsm hmap' (o := 8 * i) (by omega)
  have hsame' := keepW hpre hw
  have hnww : NoWrap (wP m) (8 * wN m) := hpre.v.sep.nw (wP m, 8 * wN m) (by simp [own, ro, shape, hpre.t0])
  have hsl : SameOn m.dmem d.dmem (rp m + BitVec.ofNat 64 (8 * atN m), 512) := SameOn.sub hsame' hsw hnww
  have h2 := SameOn.word hsl ((hS.wIn (j := 3) ⟨_, hwcell, hsw⟩).2.1) (o := 8 * i) (by omega)
  rw [h1, h2, ← add_ofNat_add]
  unfold outV
  have hr : ¬ (rl m < atN m + 64) := by omega
  simp [hpre.t0, hat, show 8 * atN m + 8 * i = 8 * (atN m + i) by omega]

theorem rl_lt0 (hpre : PreV0 m) : rl m < 2 ^ 64 := by
  have ht := hpre.t0
  have e2 : rowN m = (sw m 1).toNat := by unfold rowN; simp [ht]
  have := (sw m 1).isLt
  unfold rl
  cases hb : rowBad m
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- The row's pointer is not null where a block is read. -/
theorem rpNz (hpre : PreV0 m) (hat : atN m + 64 ≤ rl m) : (rp m).toNat ≠ 0 := by
  have hrow := rowW hpre.v (by have := hpre.t0; omega) (by omega)
  have h0 : (wP m).toNat ≤ (rp m).toNat := hrow.1
  have hnz := hpre.v.nz
  have e4 : rowBase m = wP m := by unfold rowBase; simp [hpre.t0]
  rw [e4] at hnz
  have : (wP m).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  omega

/-- **The tails of `Lanes`**: `memcpy` of the row's block or `memset`. -/
theorem step7 (hp : Placed code k) (hpre : PreV0 m)
    (hcp : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hst : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 200 [] c7 (I7 m) g st) :
    Eventually stepX (Ret m) st := by
  obtain ⟨⟨hK, hW⟩, h26, h27⟩ := id hA.p
  have hat63 : (g 18).toNat = atN m := by
    rw [hK, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hpre.v.hLt; unfold atN hI at *; omega)
  have hrl : (g 27).toNat = rl m := by
    rw [h27, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := rl_lt0 hpre; exact this)
  refine hA.walk hp w7 (by walk_ret) ?_
  auto_leaves call (
    intro st1 hl
    obtain ⟨hm, hc, hpc⟩ := hl
    have hk : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
    have hw : Wr m st1.data.dmem := Wr.leaf hW (At2H.leafFr hA rfl hm (by decide +kernel))
    have hsp : rspOf st1.data = rspOf m := (At2H.reg0 hA rfl hm 200 (by decide +kernel)).trans (below_add _ _)
    have hcs := At2H.savedOf hA hm (by decide +kernel)
    have hdf : st1.data.df = m.df := hm.df.trans hA.df
    auto_args hA hm [.rdi, .rsi, .rdx] with (W m)
    conds hc []
    rw [cond8] at hc
    have hatlt : atN m + 63 < 2 ^ 64 := by have := hpre.v.hLt; unfold atN hI at *; omega
    first
      | (have hpc' : st1.pc = Labels.label "memcpy" := hpc
         have hn := of_decide_eq_false hc
         have hlt : ((g 18).toNat + 63) % 2 ^ 64 < (g 27).toNat :=
           Classical.not_not.mp fun h => hn (Or.inr h)
         have hat : atN m + 64 ≤ rl m := by rw [hat63, hrl, Nat.mod_eq_of_lt hatlt] at hlt; omega
         have e8 : BitVec.ofNat 64 (atN m) * 8#64 = BitVec.ofNat 64 (8 * atN m) := by
           apply BitVec.eq_of_toNat_eq
           rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
           show (atN m % 2 ^ 64 * 8) % 2 ^ 64 = (8 * atN m) % 2 ^ 64
           rw [Nat.mod_eq_of_lt (show atN m < 2 ^ 64 by omega), Nat.mul_comm]
         have hsi' : st1.data.regs.get64 .rsi = rp m + BitVec.ofNat 64 (8 * atN m) := by
           rw [hsi, h26, hK, e8]
         exact tailCp hpre hcp hpc' hk hw hsp hcs hdf hdi hsi' hdx hat)
      | (have hpc' : st1.pc = Labels.label "memset" := hpc
         have hz : ¬ (atN m + 64 ≤ rl m) := fun hat => by
           rcases of_decide_eq_true hc with hp | hq
           · rw [h26] at hp; exact rpNz hpre hat hp
           · apply hq
             rw [hat63, hrl, Nat.mod_eq_of_lt hatlt]; omega
         exact tailSet hpre hst hpc' hk hw hsp hcs hdf hdi hsi hdx hz))

/-- **`Sequences::block` on `Lanes`**: the contract. -/
theorem spec0 (hp : Placed code k)
    (hrow : Spec (Labels.label X86.Code.F.Whir_lanes_row_47b037e3.sym) WhirRow8.Pre WhirRow8.Post)
    (hcp : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hst : Spec (Labels.label "memset") Memset.Pre Memset.Post) : Spec (Host.addrOf k) PreV0 PostV :=
  fun _ hpre =>
    (step0L hp hpre).bind fun _ ⟨_, hA⟩ =>
      (step6 hp hpre hrow hA).bind fun _ ⟨_, hA7⟩ => step7 hp hpre hcp hst hA7

end

end

end X86.Auto.SBlock
