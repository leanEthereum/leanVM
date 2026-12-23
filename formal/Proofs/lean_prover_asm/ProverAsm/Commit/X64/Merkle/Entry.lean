module

public import ProverAsm.Commit.X64.Merkle.Frame
public import ProverAsm.Bus.X64.Coarsen.Kit

/-!
# `MerkleBuilder::new`'s entry

`Ent`: an address that was data memory at the entry, none of the runtime's then, and off the callees'
stack. Every byte of the entry's regions (the frame, the result, the GOT slots) is (`frame_ent`,
`result_ent`, `got_ent`): it is outside the outer memory, none of the runtime's at any later state, and in
no block the run allocates. `entry_at`: the entry state is at the entry cut.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- An address that was data memory at the entry, none of the runtime's then, and off the callees'
stack. -/
def Ent (Srt : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧
    ¬InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a

/-- The runtime functions `new` calls through their GOT slots, in `runtimeSyms`' order. -/
def newGot : List Label := ["malloc", "calloc", "realloc", "free"]

end

/-! ## `NewPre`'s clauses -/

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {nl rw dw lw : Nat}

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.df (hpre : NewPre rt S σ0 nl rw dw lw m0) : m0.df = false := hpre.2.1

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.rsp16 (hpre : NewPre rt S σ0 nl rw dw lw m0) : (rspOf m0).toNat % 16 = 8 := hpre.2.2.1

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.mapped (hpre : NewPre rt S σ0 nl rw dw lw m0) : Mapped m0.dmem (reg m0 .rdi) builderBytes :=
  hpre.2.2.2.1

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.tables (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    ProverAsm.Statement.TablesAt m0 S ProverAsm.Statement.Keccak.keccakFTables :=
  hpre.2.2.2.2.1

theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.regions (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    Regions σ0 m0 S ((reg m0 .rdi, builderBytes) ::
      ProverAsm.Statement.tableRegions ProverAsm.Statement.Keccak.keccakFTables) :=
  hpre.2.2.2.2.2.1

/-- The arguments' registers. -/
theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.args (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    (reg m0 .rsi).toNat = nl ∧ (reg m0 .rdx).toNat = rw ∧ (reg m0 .rcx).toNat = dw ∧ (reg m0 .r8).toNat = lw ∧
      8 * rw < 2 ^ 64 ∧ 8 * dw < 2 ^ 64 ∧ 8 * lw < 2 ^ 64 :=
  hpre.2.2.2.2.2.2

/-- The stack's `S` bytes and the return address are none of the runtime's. -/
theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.scr (hpre : NewPre rt S σ0 nl rw dw lw m0) : ∀ p, scratchRet m0 S p → ¬σ0.own p :=
  hpre.1.2.2.2.1

/-- **`new`'s GOT slots**, from the runtime's (`gotAt_of_regions`): in place, apart from the result and
none of the runtime's. -/
theorem _root_.ProverAsm.Contract.Commit.Merkle.NewPre.got (hpre : NewPre rt S σ0 nl rw dw lw m0) :
    GotAt m0 S [(reg m0 .rdi, builderBytes)] newGot ∧
      ∀ l ∈ newGot, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) := by
  obtain ⟨⟨hg, hpw⟩, hown⟩ := ProverAsm.Bus.X64.Coarsen.gotAt_of_regions hpre.1 (NewPre.regions hpre)
    (syms := newGot) (by decide)
  refine ⟨⟨fun l hl => ?_, hpw⟩, hown⟩
  obtain ⟨hby, hnw, hap, har⟩ := hg l hl
  exact ⟨hby, hnw, hap, fun a ha => har a (List.mem_filter.mpr ⟨by
    rw [List.mem_singleton.mp ha]; exact List.mem_cons_self, by
    rw [List.mem_singleton.mp ha]; exact decide_eq_true (show 0 < builderBytes by decide)⟩)⟩

end

public section

variable {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData}

theorem toNat_ofNat_lt {i : Nat} (h : i < 2 ^ 64) : (BitVec.ofNat 64 i).toNat = i :=
  Nat.mod_eq_of_lt h

theorem apart_comm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

theorem ent_notOut {a : BitVec 64} (h : Ent Srt σ0 m0 a) : ¬Out Srt σ0 m0 a := fun ho =>
  ho.elim h.2.1 h.2.2

theorem ent_notOwn [Kraken.Labels] {σ : RtState} {d : DataMem} (hf : RtF rt σ0 m0 σ d) {a : BitVec 64}
    (h : Ent Srt σ0 m0 a) : ¬σ.own a := fun ho => by
  rcases hf.own a ho with h1 | h1
  · exact h.2.1 h1
  · unfold Unm at h1
    have := h.1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this

theorem ent_notUnm {a : BitVec 64} (h : Ent Srt σ0 m0 a) : ¬Unm m0 a := fun hu => by
  unfold Unm at hu
  have := h.1
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

theorem ent_not_blk {σ : RtState} {b : BitVec 64} {n i : Nat} (hb : Blk σ0 m0 σ b n) (hi : i < n)
    (h : Ent Srt σ0 m0 (b + BitVec.ofNat 64 i)) : False :=
  hb.not_mem h.2.1 h.1 hi rfl

/-- An address outside the callees' stack, as numbers. -/
theorem notStack {a : BitVec 64} (hS : 608 + Sc Srt ≤ (rspOf m0).toNat)
    (h : a.toNat < (rspOf m0).toNat - 608 - Sc Srt ∨ (rspOf m0).toNat - 608 ≤ a.toNat) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a := by
  have hx : (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)).toNat = (rspOf m0).toNat - (608 + Sc Srt) := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by have := (rspOf m0).isLt; omega)]; omega),
      toNat_ofNat_lt (by have := (rspOf m0).isLt; omega)]
  rw [inRange_iff (by rw [hx]; have := (rspOf m0).isLt; omega), hx]
  omega

variable [Host] {nl rw dw lw : Nat}

/-- The frame's bytes are `new`'s stack or its return address. -/
theorem frame_scr (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 ≤ S) {i : Nat} (hi : i < 616) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hb := toNat_base (m := m0) (by omega)
  have ha : (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 608 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  unfold scratchRet
  rw [inRange_iff (by omega), hx, ha]
  omega

/-- **The frame's bytes** are `Ent`. -/
theorem frame_ent (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {i : Nat} (hi : i < 616) :
    Ent Srt σ0 m0 (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := by
  have hscr := NewPre.scr hpre
  have hpre' := hpre
  obtain ⟨⟨⟨hS1, hS2, hSm⟩, -⟩, -⟩ := hpre
  have hb := toNat_base (m := m0) (by omega)
  have ha : (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 608 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  refine ⟨?_, fun ho => ?_, notStack (by omega) (.inr (by omega))⟩
  · have := hSm (S - 608 + i) (by omega)
    have heq : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 608 + i) =
        rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i :=
      BitVec.eq_of_toNat_eq (by rw [ha, toNat_add_ofNat _ _ (by omega), hx]; omega)
    rwa [heq] at this
  · exact hscr _ (frame_scr hpre' (by omega) hi) ho

/-- An address apart from the stack's `S + 8` bytes, not wrapping, is off the callees' stack. -/
theorem notStack_of_apart (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {b : BitVec 64}
    {n i : Nat} (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hnw : NoWrap b n) (hi : i < n) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [hx] at hap
  refine notStack (by omega) ?_
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The result's bytes** are `Ent`. -/
theorem result_ent (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {i : Nat} (hi : i < 328) :
    Ent Srt σ0 m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := (NewPre.regions hpre).1 _ List.mem_cons_self
  exact ⟨(NewPre.mapped hpre) i hi, hown i hi, notStack_of_apart hpre hS hap hnw hi⟩

/-- **A GOT slot's bytes** are `Ent`. -/
theorem got_ent (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {l : Label} (hl : l ∈ newGot)
    {i : Nat} (hi : i < 8) : Ent Srt σ0 m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hby, hnw, hap, -⟩ := (NewPre.got hpre).1.1 l hl
  refine ⟨?_, (NewPre.got hpre).2 l hl i hi, notStack_of_apart hpre hS hap hnw hi⟩
  rw [hby i (by rw [Int.toBytes_length]; exact hi)]
  rfl

/-- A region apart from the stack's `S + 8` bytes is apart from the frame. -/
theorem apart_frame (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 ≤ S) {b : BitVec 64} {n : Nat}
    (hap : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart (rspOf m0 - BitVec.ofNat 64 608) 616 b n := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have hb := toNat_base (m := m0) (by omega)
  unfold Apart at *
  rw [hx] at hap
  rw [hb]
  omega

omit [Host] in
theorem gotLabel_eq : gotLabel "malloc" = "malloc@GOTPCREL" ∧ gotLabel "calloc" = "calloc@GOTPCREL" ∧
    gotLabel "realloc" = "realloc@GOTPCREL" ∧ gotLabel "free" = "free@GOTPCREL" := by
  decide

/-- **The entry** is at the entry cut. -/
theorem entry_at {k : Nat} (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) :
    At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) entry
      (fun _ d => RtF rt σ0 m0 σ0 d.dmem ∧ d.df = false) (entryG m0 608 gotLabs) ⟨m0, Host.addrOf k⟩ := by
  have hpre' := hpre
  have hrtf := rtF_entry hpre.1
  have hdf := NewPre.df hpre
  have hreg := (NewPre.regions hpre).1
  obtain ⟨hgot, hgpw⟩ := (NewPre.got hpre).1
  obtain ⟨⟨⟨hS1, hS2, hSm⟩, -⟩, -⟩ := hpre
  have hregs := entry_regions (k := k) (m0 := m0)
  have hga : ∀ l ∈ newGot, NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    fun l hl => ⟨(hgot l hl).2.1, (hgot l hl).2.2.1⟩
  have hra := (hreg _ List.mem_cons_self).1
  have hmalloc : newGot = ["malloc", "calloc", "realloc", "free"] := rfl
  have hent : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (entry.envAt k (entryG m0 608 gotLabs) m0).regions[r]? = some (b, n) →
      ∀ i < n, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    rw [hregs] at hr
    rcases r with _ | _ | _ | _ | _ | _ | r <;> simp at hr <;> obtain ⟨rfl, rfl⟩ := hr
    · exact frame_ent hpre' hS hi
    · exact result_ent hpre' hS hi
    · exact got_ent hpre' hS (by simp [newGot]) hi
    · exact got_ent hpre' hS (by simp [newGot]) hi
    · exact got_ent hpre' hS (by simp [newGot]) hi
    · exact got_ent hpre' hS (by simp [newGot]) hi
  have hwf : (entry.envAt k (entryG m0 608 gotLabs) m0).WF := by
    refine Env.wf_of (allOf_of_forall fun e he => ?_) ?_
    · obtain ⟨r, hr⟩ := List.getElem?_of_mem he
      refine ⟨fun i hi => (hent r e.1 e.2 hr i hi).1, ?_⟩
      rw [hregs] at hr
      rcases r with _ | _ | _ | _ | _ | _ | r <;> simp at hr <;> subst hr
      · unfold NoWrap; rw [toNat_base (by omega)]; omega
      · exact hra.1
      · exact (hga "malloc" (by simp [newGot])).1
      · exact (hga "calloc" (by simp [newGot])).1
      · exact (hga "realloc" (by simp [newGot])).1
      · exact (hga "free" (by simp [newGot])).1
    · rw [hregs]
      have hres : List.Pairwise (fun r r' : BitVec 64 × Nat => Apart r.1 r.2 r'.1 r'.2)
          ((reg m0 .rdi, 328) :: newGot.map fun l => (gotAddr l, 8)) := by
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_map.mpr hgpw⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact apart_comm ((hgot l hl).2.2.2 _ List.mem_cons_self)
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hres⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact apart_frame hpre' (by omega) hra.2
      · exact apart_frame hpre' (by omega) (hga "malloc" (by simp [newGot])).2
      · exact apart_frame hpre' (by omega) (hga "calloc" (by simp [newGot])).2
      · exact apart_frame hpre' (by omega) (hga "realloc" (by simp [newGot])).2
      · exact apart_frame hpre' (by omega) (hga "free" (by simp [newGot])).2
  refine At2.entry2 hwf.toWFRo (fun w hw i hi => ?_)
    (fun r b n hr i hi => ent_notOut (hent r b n hr i hi)) ⟨hrtf, hdf⟩
  obtain ⟨g1, g2, g3, g4⟩ := gotLabel_eq
  have hb : ∀ l ∈ newGot, ∀ i < 8, m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
    rw [Nat.zero_add, (hgot l hl).1 i (by rw [Int.toBytes_length]; exact hi)]
    simp only [toBytes_byteOf, List.getElem_map, List.getElem_range]
  simp only [gotWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hb "malloc" (by simp [newGot]) i hi
  · exact hb "calloc" (by simp [newGot]) i hi
  · exact hb "realloc" (by simp [newGot]) i hi
  · exact hb "free" (by simp [newGot]) i hi

end

end ProverAsm.Commit.X64.Merkle
