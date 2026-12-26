module

public import ProverX64V3Clmul.Shim.Drop.Hints.Layout
public import ProverX64V3Clmul.Shim.Drop.Hints.Bits
public import ProverX64V3Clmul.Shim.Drop.Env

/-!
# The hint map's drop: the environments its blocks run in

Each block of `drop_glue::<HashMap<u32, Vec<RHint>>>` runs from one of the start states of
`Hints.Exec` in an environment `E` whose region 0 is the frame. This module gives, at a state of the
run (`Tail`), the areas those regions are (the map, the jump table, `free`'s GOT slot, a group's
control bytes, a bucket, an `RHint`), the environments' well-formedness, the start states' matches,
and the words a block reads: the frame's locals (`LW`), the map's fields, the buckets' and the
`RHint`s' words, which keep their entry values until the drop frees their block.
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

@[expose] public section

/-- A block's environment: region 0 the frame, then `rest`, the return address `ret`. -/
abbrev E (m0 m : MachineData) (rest : List Blk) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine m (frm hF m0 :: rest) (fun _ ↦ 0) ret

/-- The frame's word at `off` holds `v`. -/
abbrev LW [Kraken.Labels] (m0 : MachineData) (d : DataMem) (off v : Nat) : Prop :=
  wordOf d (fb m0 + BitVec.ofNat 64 off) 8 = v

/-- `free`'s GOT slot. -/
abbrev got [Kraken.Labels] : Blk := (gotAddr "free", 8)

end

public section


variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

section
variable (C : Cx k rt S Sf σ h m0 mp)
  (B : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st)
include C B

/-! ## Areas -/

theorem Cx.frmOk : Mapped st.data.dmem (frm hF m0).1 (frm hF m0).2 ∧ NoWrap (frm hF m0).1 (frm hF m0).2 :=
  ⟨C.V.frm_mapped (B.kept C.P), C.V.frm_noWrap⟩

theorem Cx.mapA : (Mapped st.data.dmem h 32 ∧ NoWrap h 32) ∧ Apart (frm hF m0).1 (frm hF m0).2 h 32 :=
  C.V.area_obj (B.kept C.P) (o := (h, 32)) (by simp [objs]) within_self (by decide)

theorem Cx.jtArea : (Mapped st.data.dmem jtA 64 ∧ NoWrap jtA 64) ∧ Apart (frm hF m0).1 (frm hF m0).2 jtA 64 :=
  C.V.area_obj (B.kept C.P) (o := (jtA, 64)) (by simp [objs]) within_self (by decide)

theorem Cx.gotArea : (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧
    Apart (frm hF m0).1 (frm hF m0).2 got.1 got.2 :=
  C.V.area_got (B.kept C.P)

theorem Cx.grpArea (hd : d <+: pre m0 h (itm m0 h)) {g : Nat} (hg : 16 * g ≤ msk m0 h) :
    (Mapped st.data.dmem (ctl m0 h + BitVec.ofNat 64 (16 * g)) 16 ∧
      NoWrap (ctl m0 h + BitVec.ofNat 64 (16 * g)) 16) ∧
    Apart (frm hF m0).1 (frm hF m0).2 (ctl m0 h + BitVec.ofNat 64 (16 * g)) 16 :=
  C.V.area_blk (B.kept C.P) C.table_mem (C.table_not hd) (C.group_in hg) (by decide)

theorem Cx.bkArea (hd : d <+: pre m0 h (itm m0 h)) {t : Nat} (ht : t < itm m0 h) :
    (Mapped st.data.dmem (bk m0 h t) 32 ∧ NoWrap (bk m0 h t) 32) ∧
      Apart (frm hF m0).1 (frm hF m0).2 (bk m0 h t) 32 :=
  C.V.area_blk (B.kept C.P) C.table_mem (C.table_not hd) (C.bucket_in (C.fiAt_le ht).1).1 (by decide)

theorem Cx.elArea {t j : Nat} (ht : t < itm m0 h) (hj : j < vlen m0 h t)
    (hn : (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t) ∉ d) :
    (Mapped st.data.dmem (elem m0 h t j) 40 ∧ NoWrap (elem m0 h t j) 40) ∧
      Apart (frm hF m0).1 (frm hF m0).2 (elem m0 h t j) 40 :=
  C.V.area_blk (B.kept C.P) (C.vec_blk ht (by omega)).2.1 hn (C.elem_in ht hj) (by decide)

end

/-! ## Areas apart -/

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

theorem Cx.map_grp {g : Nat} (hg : 16 * g ≤ msk m0 h) :
    Apart h 32 (ctl m0 h + BitVec.ofNat 64 (16 * g)) 16 :=
  C.V.apart_ob (o := (h, 32)) (by simp [objs]) C.table_mem within_self (C.group_in hg) (by decide) (by decide)

theorem Cx.jt_el {t j : Nat} (ht : t < itm m0 h) (hj : j < vlen m0 h t) :
    Apart jtA 64 (elem m0 h t j) 40 :=
  C.V.apart_ob (o := (jtA, 64)) (by simp [objs]) (C.vec_blk ht (by omega)).2.1 within_self
    (C.elem_in ht hj) (by decide) (by decide)

theorem Cx.el_got {t j : Nat} (ht : t < itm m0 h) (hj : j < vlen m0 h t) :
    Apart (elem m0 h t j) 40 got.1 got.2 :=
  C.V.apart_bg (C.vec_blk ht (by omega)).2.1 (C.elem_in ht hj) (by decide)

theorem Cx.jt_got : Apart jtA 64 got.1 got.2 :=
  C.V.apart_og (o := (jtA, 64)) (by simp [objs]) within_self (by decide)

theorem Cx.map_got : Apart h 32 got.1 got.2 :=
  C.V.apart_og (o := (h, 32)) (by simp [objs]) within_self (by decide)

end

/-! ## Well-formed environments -/


section
variable (C : Cx k rt S Sf σ h m0 mp)
  (B : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st)
include C B

/-- A field of the map, unchanged. -/
theorem Cx.field {j : Nat} (hj : j < 4) :
    wordOf st.data.dmem (h + BitVec.ofNat 64 (8 * j)) 8 = fieldOf m0.dmem h j :=
  B.wordOf_obj C.V C.P (o := (h, 32)) (by simp [objs]) (within_add (C.V.obj (h, 32) (by simp [objs])).2.1
    (by omega) (by decide))

/-- A byte of the table, before the drop frees it. -/
theorem Cx.tbl_get (hd : d <+: pre m0 h (itm m0 h)) {a : BitVec 64}
    (ha : InRange (table (ctl m0 h) (msk m0 h)).1 (table (ctl m0 h) (msk m0 h)).2 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  B.get_blk C.V C.P C.table_mem (C.table_not hd) ha

/-- A word of a bucket, before the drop frees the table. -/
theorem Cx.bk_word (hd : d <+: pre m0 h (itm m0 h)) {t : Nat} (ht : t < itm m0 h) {off n : Nat}
    (ho : off + n ≤ 32) (hn : 0 < n) :
    wordOf st.data.dmem (bk m0 h t + BitVec.ofNat 64 off) n = wordOf m0.dmem (bk m0 h t + BitVec.ofNat 64 off) n :=
  B.wordOf_blk C.V C.P C.table_mem (C.table_not hd)
    (Within.trans (within_add (C.bkArea B hd ht).1.2 ho hn) (C.bucket_in (C.fiAt_le ht).1).1)

end

/-! ## Memory a run keeps -/

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- A frame word in the locals, the same in two memories that agree on the locals. -/
theorem Cx.loc_word {d d' : DataMem} (hl : ∀ a, Loc hF m0 a → d'.get? a = d.get? a) {off : Nat}
    (h8 : 8 ≤ off) (h48 : off + 8 ≤ 48) :
    wordOf d' (fb m0 + BitVec.ofNat 64 off) 8 = wordOf d (fb m0 + BitVec.ofNat 64 off) 8 :=
  C.V.loc_word hl h8 h48

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem Cx.got_byte {d : List Blk} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st) {j : Nat}
    (hj : j < 8) : st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got C.V C.P hj]
  obtain ⟨hm, hw⟩ := (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1
  rw [get?_of_wordOf hm hj, hw, LibcWitness.byteOf_eq]

/-- A word of the `j`th `RHint` of the `t`th full bucket, before the drop frees its bucket's buffer. -/
theorem Cx.el_word {t j j' : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j') st) (ht : t < itm m0 h) (hj : j < vlen m0 h t)
    (hj' : j' ≤ vlen m0 h t) {off n : Nat} (ho : off + n ≤ 40) (hn : 0 < n) :
    wordOf st.data.dmem (elem m0 h t j + BitVec.ofNat 64 off) n =
      wordOf m0.dmem (elem m0 h t j + BitVec.ofNat 64 off) n := by
  obtain ⟨-, hm, hnot⟩ := C.vec_blk ht (by omega)
  exact T.wordOf_blk C.V C.P hm (hnot j' hj')
    ((within_add (C.elArea T ht hj (hnot j' hj')).1.2 ho hn).trans (C.elem_in ht hj))

end

/-! ## The start states' matches -/


section
variable [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 hF.P) (ret : BitVec 64)
include hr

omit [Host] in
theorem m_n : Match (E m0 m [] ret) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

omit [Host] in
theorem m_g7 {a : BitVec 64} (ha : m.regs.get64 .rbp = a) (hal : a.toNat % 16 = 0) :
    Match (E m0 m [(a, 16)] ret) g7S m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, ha.trans (BitVec.add_zero _).symm, trivial⟩
    trivial ⟨align16 hal, trivial⟩ trivial

omit [Host] in
theorem m_g0 {c : BitVec 64} (h8 : LW m0 m.dmem 8 h.toNat) (hc : wordOf m.dmem h 8 = c.toNat)
    (hal : c.toNat % 16 = 0) :
    Match (E m0 m [(h, 32), (c, 16)] ret) gS0 m :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial ⟨align16 hal, trivial⟩
    ⟨(load_frame h8).trans (BitVec.add_zero _).symm,
      (by
        show (E m0 m _ ret).load 1 0 8 = c + BitVec.ofInt 64 0
        rw [load_rest (r := 0) rfl, BitVec.add_zero, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (BitVec.add_zero _).symm),
      trivial⟩

omit [Host] in
theorem m_bk {a : BitVec 64} (hc : m.regs.get64 .rcx = a + BitVec.ofNat 64 32) :
    Match (E m0 m [(a, 32)] ret) bkS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, hc, trivial⟩ trivial trivial trivial

omit [Host] in
theorem m_k {a : BitVec 64} (h32 : LW m0 m.dmem 32 (a + BitVec.ofNat 64 32).toNat) :
    Match (E m0 m [(a, 32)] ret) kS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial
    ⟨load_frame h32, trivial⟩


omit [Host] in
theorem m_f (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [got] ret) fS m :=
  m_got ret (r := 0) (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_t (h8 : LW m0 m.dmem 8 h.toNat)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(h, 32), got] ret) tS m :=
  m_got ret (r := 1) (match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial
    trivial ⟨(load_frame h8).trans (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
theorem m_rh {e : BitVec 64} (h14 : m.regs.get64 .r14 = e + BitVec.ofNat 64 16)
    (h15 : m.regs.get64 .r15 = jtA) (htag : wordOf m.dmem e 4 < 16)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (E m0 m [(e, 40), (jtA, 64), got] ret) rhS m :=
  m_got ret (r := 2) (match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, h14, h15.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩
    ⟨by
      show ((E m0 m _ ret).load 1 0 4).toNat < 16
      rw [load_rest (r := 0) rfl, BitVec.toNat_ofNat]
      simp only [BitVec.add_zero]
      have := wordOf_lt m.dmem e 4
      rw [Nat.mod_eq_of_lt (by omega)]
      exact htag, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

end

omit [Host] in
theorem m_e [Kraken.Labels] (hh : reg m0 .rdi = h) :
    Match (E m0 m0 [(h, 32)] 0) eS m0 :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(h, 32)]) (hF.P + 8) 0).trans (BitVec.add_zero _)).symm, hh.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial

end

end ProverX64V3Clmul.Shim.Drop.Hints
