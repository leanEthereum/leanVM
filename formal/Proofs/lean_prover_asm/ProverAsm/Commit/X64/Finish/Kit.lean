module

public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Commit.X64.Finish.Cuts

/-!
# What `finish`'s and `drop_in_place::<Progress>`'s cut proofs share

A function with an `fsz`-byte frame entered from `m0` under `RtPre rt S σ0 m0`, whose outer memory
`OutF` is the runtime's memory at the entry, the stack below the frame and `X`: the blocks the
function hands back to the runtime (`realloc`'s old buffer, the blocks `free` takes). A byte the
function only reads (`MineF`) is data memory at the entry, none of these and not on the stack; no
cut's dirty range reaches it (`mineF_kept`). The runtime's state along the function is `RtIn`: what
it owns was its own at the entry, not data memory then, or in `X`.

`At2.tail`: a leaf that jumps out of the function (a tail call) with the frame popped and the
callee-saved registers restored is at RSP and at the return address of the entry.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Coarsen (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The outer memory of a function with an `fsz`-byte frame: the runtime's memory at the entry, the
stack below the frame, and `X`. -/
def OutF (σ0 : RtState) (S fsz : Nat) (m0 : MachineData) (X : BitVec 64 → Prop) (a : BitVec 64) :
    Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a ∨ X a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's,
not in `X`. -/
def MineF (σ0 : RtState) (S : Nat) (m0 : MachineData) (X : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a ∧ ¬X a

/-- The runtime at `σ` in `d`: its invariant, its live blocks apart from its memory and mapped, its GOT
slots, its memory what it owned at the entry, was not data memory then, or is in `X`. -/
def RtIn [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (X : BitVec 64 → Prop)
    (σ : RtState) (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ X a

/-- A cut's dirty ranges lie in its frame, region 0 of `fsz + 8` bytes. -/
def DirtyF (fsz : Nat) (c : Cut2) : Bool :=
  c.rs[0]? == some (17, fsz + 8) && c.dirty.all fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)

section
variable [Kraken.Labels] {rt : Runtime} {S fsz : Nat} {σ0 σ : RtState} {m0 : MachineData} {X : BitVec 64 → Prop}

theorem stack_facts (hrt : RtPre rt S σ0 m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hrt.1.1, hrt.1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine ⟨?_, hrt.2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [rsp_sub hS0]; omega) (by rw [rsp_sub hS0]; omega)
  exact hrt.1.2.2 i hi

omit [Kraken.Labels] in
/-- An 8-byte slot none of whose bytes is in a nonempty range is apart from it. -/
private theorem slot_apart {g b : BitVec 64} {n : Nat} (hb : NoWrap b n) (hn : 0 < n)
    (h : ∀ i < 8, ¬InRange b n (g + BitVec.ofNat 64 i)) : Apart g 8 b n := by
  unfold Apart
  unfold NoWrap at hb
  have key : ∀ i < 8, ¬(b.toNat ≤ g.toNat + i ∧ g.toNat + i < b.toNat + n) := fun i hi hc =>
    h i hi (by rw [inRange_iff hb, toNat_add_ofNat g i (by omega)]; omega)
  rcases Nat.lt_or_ge g.toNat b.toNat with hlt | hge
  · have := key (b.toNat - g.toNat); omega
  · have := key 0; omega

/-- **The GOT slots of runtime functions, as the loader's** (`GotAt`): under `RtPre`, the slots of `syms`,
in `runtimeSyms`' order, hold their functions (`GotSlots`), off the stack (`GotOffStack`), apart from the
nonempty regions of `rs` that `Regions` places (`GotApart`), and none of the runtime's. -/
theorem gotAt_of_regions {syms : List Label} {rs : List (BitVec 64 × Nat)} (hrt : RtPre rt S σ0 m0)
    (hr : Regions σ0 m0 S rs) (hs : syms.Sublist runtimeSyms) :
    GotAt m0 S (rs.filter fun r => 0 < r.2) syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ0.own (off (gotAddr l) i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨-, -, -, -, hgs, hgo⟩ := hrt
  refine ⟨⟨fun l hl => ?_, hgs.2.2.sublist hs⟩, fun l hl i hi => (hgs.1 l (hs.subset hl)).2.2 i hi⟩
  have hl' := hs.subset hl
  obtain ⟨hw, hnw, -⟩ := hgs.1 l hl'
  refine ⟨bytesAt_of_word hw, hnw, slot_apart ?_ (by omega) (hgo l hl'), fun a ha => ?_⟩
  · unfold NoWrap; rw [rsp_sub hS0]; omega
  obtain ⟨ha, hpos⟩ := List.mem_filter.mp ha
  obtain ⟨⟨hnwa, -⟩, -, hga⟩ := hr.1 a ha
  exact slot_apart hnwa (of_decide_eq_true hpos) fun i hi => hga l hl' i hi

/-- A byte of the frame, from `fsz` below the entry's RSP to its return address. -/
theorem frame_stack (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The outer memory is the runtime's at the entry, on the stack, or in `X`. -/
theorem out_cases (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : OutF σ0 S fsz m0 X a) :
    σ0.own a ∨ scratchRet m0 S a ∨ X a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine h.imp id fun h => h.imp (fun h => ?_) id
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- The outer memory is the runtime's at the entry, the scratch stack, or in `X`. -/
theorem out_scratch (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : OutF σ0 S fsz m0 X a) :
    σ0.own a ∨ scratch m0 S a ∨ X a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine h.imp id fun h => h.imp (fun h => ?_) id
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

theorem MineF.not_out (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : MineF σ0 S m0 X a) :
    ¬OutF σ0 S fsz m0 X a := fun ho =>
  (out_cases hrt ho).elim h.2.1 fun ho => ho.elim h.2.2.1 h.2.2.2

omit [Kraken.Labels] in
theorem MineF.not_unm {a : BitVec 64} (h : MineF σ0 S m0 X a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, off the stack, none the runtime's, none in
`X`. -/
theorem mineF_of_region (hrt : RtPre rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    (hX : ∀ i < n, ¬X (off b i)) {i : Nat} (hi : i < n) : MineF σ0 S m0 X (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_, hX i hi⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory (when `X` is off
the stack). -/
theorem frame_ok (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hX : ∀ a, X a → ¬scratchRet m0 S a)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬OutF σ0 S fsz m0 X a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hs := frame_stack hrt hS h1 h2
  obtain ⟨hm, ho⟩ := stack_ok hrt hs
  refine ⟨hm, ho, fun h => h.elim ho fun h => h.elim (fun h => ?_) fun h => hX a h hs⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-! ## Along the function -/

/-- The runtime owns no byte the function only reads. -/
theorem RtIn.not_mine {d : MachineData} (h : RtIn rt σ0 m0 X σ d) {a : BitVec 64}
    (ha : MineF σ0 S m0 X a) : ¬σ.own a := fun ho =>
  (h.2.2.2 a ho).elim ha.2.1 fun h => h.elim ha.not_unm ha.2.2.2

/-- The runtime owns no stack byte. -/
theorem RtIn.not_stack (hrt : RtPre rt S σ0 m0) (hX : ∀ a, X a → ¬scratchRet m0 S a) {d : MachineData}
    (h : RtIn rt σ0 m0 X σ d) {a : BitVec 64} (ha : scratchRet m0 S a) : ¬σ.own a := fun ho => by
  obtain ⟨hm, hn⟩ := stack_ok hrt ha
  rcases h.2.2.2 a ho with h | h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hX a h ha

/-- `RtIn` across writes the runtime does not own, to none of its GOT slots, that keep data memory. -/
theorem RtIn.frame {d d' : MachineData} (h : RtIn rt σ0 m0 X σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → ¬σ.own a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i)) : RtIn rt σ0 m0 X σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun a ha => hs a fun hr => hR a hr ha,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.2.2.1 hs hgot, h.2.2.2⟩

omit [Kraken.Labels] in
theorem scratch_ret {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) : scratchRet m S a := by
  unfold scratch at h; unfold scratchRet InRange at *; omega

/-- A callee's stack, entered `fsz` bytes below the entry's RSP with `Sr` bytes, is the function's. -/
theorem callee_stack (hrt : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - fsz + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - fsz - Sr := by rw [rsp_sub (by omega), hf]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack is outer memory and below the frame. -/
theorem callee_out (hrt : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratch d Sr a) :
    OutF σ0 S fsz m0 X a ∧ a.toNat < (rspOf m0).toNat - fsz := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - fsz - Sr := by rw [rsp_sub (by omega), hf]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A callee's runtime precondition**, entered `fsz` bytes below the entry's RSP. -/
theorem callee_rtPre (hrt0 : RtPre rt S σ0 m0) (hX : ∀ a, X a → ¬scratchRet m0 S a) {Sr : Nat}
    (hSr : Sr + fsz ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    (hk : Kept m0.dmem d.dmem) (hrt : RtIn rt σ0 m0 X σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt0
  have hf := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1,
    fun a ha => hrt.not_stack hrt0 hX (callee_stack hrt0 hSr hd ha).1, hrt.2.2.1,
    fun l hl i hi ha => hrt0.2.2.2.2.2 l hl i hi (callee_stack hrt0 hSr hd ha).1⟩
  have := hk _ (hrt0.1.2.2 (S - fsz - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf]; omega), rsp_sub (by omega), hf]
    omega
  rwa [he] at this

end

/-! ## Words -/

theorem ofBytes_range (f : Nat → UInt8) (n : Nat) :
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i ↦ (f i).toNat * 256 ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, natOfBytes_append_single, ih,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, List.length_map,
      List.length_range, Nat.mul_comm]

/-- A load of a word the memory holds. -/
theorem load_of_wordAt {env : Env} {r o n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) n v) : env.load r o n = BitVec.ofNat 64 v := by
  unfold Env.load
  rw [ofBytes_natCast, ofBytes_range, BitVec.ofInt_natCast, ← h.2]
  unfold wordOf
  simp only [addr_add]

/-- `RtPost` with a larger gift. -/
theorem RtPost.mono [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') (hG : ∀ a, G a → G' a) : RtPost rt S σ σ' G' m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h => h.imp id fun h => h.imp id fun h => h.imp (hG a) id,
    fun a ha => (h.2.2.2.2.1 a ha).imp id fun h => h.imp id (hG a), h.2.2.2.2.2⟩

/-- **Two runtime calls in a row**, the second with RSP where the first began and no more stack,
its gift in the first's. -/
theorem RtPost.trans [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ1 σ2 : RtState} {G G' : BitVec 64 → Prop}
    {m0 m1 m2 : MachineData} (h1 : RtPost rt S σ0 σ1 G m0 m1) (h2 : RtPost rt S' σ1 σ2 G' m1 m2)
    (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S) (hG : ∀ a, G' a → G a) (hS0 : S ≤ (rspOf m0).toNat) :
    RtPost rt S σ0 σ2 G m0 m2 := by
  have hk := h1.1.2
  have hunm : ∀ a, (m1.dmem.get? a).isNone → (m0.dmem.get? a).isNone := fun a h => by
    cases h0 : m0.dmem.get? a with
    | none => rfl
    | some _ =>
      have := hk a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hscr : ∀ a, scratch m1 S' a → scratch m0 S a := fun a h => by
    unfold scratch at h ⊢
    rw [hrsp] at h
    rw [inRange_iff (by rw [rsp_sub (by omega)]; have := (rspOf m0).isLt; omega), rsp_sub (by omega)]
      at h ⊢
    omega
  have hown : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a := h1.2.2.2.2.1
  refine ⟨⟨fun r hr => (h2.1.1 r hr).trans (h1.1.1 r hr), hk.trans h2.1.2⟩, h2.2.1, h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1 |>.mono fun a h => ?_, fun a ha => ?_, h2.2.2.2.2.2⟩
  · rcases h with (h | h | h | h) | (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (hown a h).elim .inl fun h => h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inr (.inl h))
    · exact .inr (.inl (hscr a h))
    · exact .inr (.inr (.inl (hG a h)))
    · exact .inr (.inr (.inr (hunm a h)))
  · rcases h2.2.2.2.2.1 a ha with h | h | h
    · exact hown a h
    · exact .inr (.inl (hunm a h))
    · exact .inr (.inr (hG a h))

/-! ## The cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S fsz : Nat} {σ0 : RtState} {m0 : MachineData}
  {X : BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- A cut's state in the function, with no heap part. -/
abbrev AtF (k : Nat) (m0 : MachineData) (fsz : Nat) (σ0 : RtState) (S : Nat) (X : BitVec 64 → Prop)
    (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  At2 k m0 fsz (OutF σ0 S fsz m0 X) (fun _ _ => False) c P g st

/-- The frame's base. -/
theorem base17 (hA : AtF k m0 fsz σ0 S X c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- **A dirty byte** is a frame byte. -/
theorem dirty_frame (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st)
    (hc : DirtyF fsz c = true) {a : BitVec 64} (h : InLim (c.envAt k g st.data) c.dirty a) :
    (rspOf m0).toNat - fsz ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  simp only [DirtyF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨h0, hsz⟩ := hd q hq
  rw [h0, Cut.regions_get, hrs] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, rsp_sub (by omega)] at h1 h2
  omega

/-- **A byte the function only reads is as at the entry.** -/
theorem mineF_kept (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st)
    (hc : DirtyF fsz c = true) {a : BitVec 64} (ha : MineF σ0 S m0 X a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · obtain ⟨h1, h2⟩ := dirty_frame hrt hS hA hc h
    exact ha.2.2.1 (frame_stack hrt hS h1 h2)
  · exact h
  · exact ha.not_out hrt h
  · exact ha.not_unm h

/-- The runtime owns no frame byte. -/
theorem RtIn.not_frame (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hX : ∀ a, X a → ¬scratchRet m0 S a)
    {σ : RtState} {d : MachineData} (h : RtIn rt σ0 m0 X σ d) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - fsz ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a :=
  h.not_stack hrt hX (frame_stack hrt hS h1 h2)

/-! ## A cut's regions -/

/-- A region of a cut: the frame, or bytes the function only reads. -/
def RegOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (X : BitVec 64 → Prop) (fsz : Nat)
    (b : BitVec 64) (n : Nat) : Prop :=
  (b = rspOf m0 - BitVec.ofNat 64 fsz ∧ n = fsz + 8) ∨ ∀ i < n, MineF σ0 S m0 X (b + BitVec.ofNat 64 i)

/-- A frame byte, by offset. -/
theorem frame_byte (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {i : Nat} (hi : i < fsz + 8) :
    (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - fsz + i := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]

/-- A region's bytes are data memory at the entry and none of the outer memory. -/
theorem RegOk.facts (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hX : ∀ a, X a → ¬scratchRet m0 S a)
    {b : BitVec 64} {n : Nat} (h : RegOk σ0 S m0 X fsz b n) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬OutF σ0 S fsz m0 X (b + BitVec.ofNat 64 i) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · have := frame_byte hrt hS hi
    have := stack_facts hrt
    obtain ⟨h1, -, h3⟩ := frame_ok hrt hS hX (a := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)
      (by omega) (by omega)
    exact ⟨h1, h3⟩
  · exact ⟨(h i hi).1, (h i hi).not_out hrt⟩

/-- The runtime owns no byte of a region. -/
theorem RegOk.not_own (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hX : ∀ a, X a → ¬scratchRet m0 S a)
    {b : BitVec 64} {n : Nat} (h : RegOk σ0 S m0 X fsz b n) {σ : RtState} {d : MachineData}
    (hσ : RtIn rt σ0 m0 X σ d) {i : Nat} (hi : i < n) : ¬σ.own (b + BitVec.ofNat 64 i) := by
  rcases h with ⟨rfl, rfl⟩ | h
  · have := frame_byte hrt hS hi
    have := stack_facts hrt
    exact hσ.not_frame hrt hS hX (by omega) (by omega)
  · exact hσ.not_mine (h i hi)

/-- **A callee's footprint misses a region**: the runtime's memory, the callee's scratch stack
`fsz` below the entry's RSP, and a gift in `X`. -/
theorem RegOk.call_apart (hrt : RtPre rt S σ0 m0) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    (hX : ∀ a, X a → ¬scratchRet m0 S a) {b : BitVec 64} {n : Nat} (h : RegOk σ0 S m0 X fsz b n)
    {σ : RtState} {d d1 : MachineData} (hσ : RtIn rt σ0 m0 X σ d)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop} (hG : ∀ a, G a → X a)
    {i : Nat} (hi : i < n) :
    ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨ G (b + BitVec.ofNat 64 i)) := by
  have hS : fsz ≤ S := by omega
  rintro (ho | hs | hg)
  · exact h.not_own hrt hS hX hσ hi ho
  · obtain ⟨ho, hlt⟩ := callee_out (X := X) hrt hSr hd hs
    rcases h with ⟨rfl, rfl⟩ | h
    · have := frame_byte hrt hS hi
      have := stack_facts hrt
      omega
    · exact (h i hi).not_out hrt ho
  · have hx := hG _ hg
    rcases h with ⟨rfl, rfl⟩ | h
    · have := frame_byte hrt hS hi
      have := stack_facts hrt
      exact hX _ hx (frame_stack hrt hS (by omega) (by omega))
    · exact (h i hi).2.2.2 hx

omit [Host] in
/-- A byte of a range of `lim`, each within its region, is a byte of a region. -/
theorem inLim_region {env : Env} (hwf : env.WFRo) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, ∀ b n, env.regions[q.1]? = some (b, n) → q.2.2 ≤ n) {a : BitVec 64}
    (h : InLim env lim a) :
    ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧
      ∃ i < n, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have := hlim q hq b sz hb
  have hnw := hwf.noWrap q.1 b sz hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact ⟨q.1, b, sz, hb, i, hi, rfl⟩

/-- **The runtime across a leaf** whose writes lie in the cut's regions. -/
theorem rtIn_leaf (hrt0 : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hX : ∀ a, X a → ¬scratchRet m0 S a)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz Out H c P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 X fsz b n)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim (c.envAt k g st.data) lim (gotAddr l + BitVec.ofNat 64 i))
    {σ : RtState} (hσ : RtIn rt σ0 m0 X σ st.data) : RtIn rt σ0 m0 X σ st'.data := by
  refine hσ.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => ?_) hgot
  obtain ⟨r, b, n, hb, i, hi, rfl⟩ := inLim_region hA.wf (fun q hq b n hb => by
    have := of_decide_eq_true (List.all_eq_true.mp hl q hq)
    rwa [sizeAt_of (c := c.toCut) (g := g) hb] at this) ha
  exact (hreg r b n hb).not_own hrt0 hS hX hσ hi

/-- A byte of ranges of the frame below its return address is on the scratch stack. -/
theorem inLim_scratch (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 fsz Out H c P g st)
    (hrs : c.rs[0]? = some (17, fsz + 8)) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz)) = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) l a) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨h0, hsz⟩ := hl q hq
  rw [h0, Cut.regions_get, hrs] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hbase : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base]; bv_omega
  rw [hbase, rsp_sub (by omega)] at h1 h2
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- No byte of the runtime's GOT slots is in ranges of the frame below its return address
(`GotOffStack`). -/
theorem got_not_frame (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 fsz Out H c P g st)
    (hrs : c.rs[0]? = some (17, fsz + 8)) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz)) = true) :
    ∀ s ∈ runtimeSyms, ∀ i < 8, ¬InLim (c.envAt k g st.data) l (gotAddr s + BitVec.ofNat 64 i) :=
  fun s hs i hi h => hrt.2.2.2.2.2 s hs i hi (scratch_ret (inLim_scratch hrt hS hA hrs hl h))

/-- A load of a `usize` of bytes the function only reads. -/
theorem load_mine (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st)
    (hc : DirtyF fsz c = true) {r : Nat} {b : BitVec 64} {sz o v : Nat}
    (hb : (c.envAt k g st.data).regions[r]? = some (b, sz)) (hu : UsizeAt m0.dmem (b + BitVec.ofNat 64 o) v)
    (hm : ∀ i < 8, MineF σ0 S m0 X (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v :=
  ProverAsm.Bus.X64.Coarsen.load_usize hb
    (ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq hu fun i hi => mineF_kept hrt hS hA hc (hm i hi))

/-- A GOT slot's base ghost is the slot's address, at a cut that places it. -/
theorem got_ghost {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz Out H c P g st) {r j : Nat} {l : Label} (hrs : c.rs[r]? = some (j, 8))
    (hl : c.S.labels.lookup (gotLabel l) = some r) : g j = gotAddr l := by
  have hb : (c.envAt k g st.data).regions[r]? = some (g j, 8) := by
    show (c.regions g)[r]? = _; rw [Cut.regions_get, hrs]; rfl
  rw [← Env.base_eq hb]
  exact hA.m.labels _ _ hl

/-! ## A tail call -/

/-- A tail-call leaf: RSP at the entry's (the frame popped), the callee-saved registers the entry's,
the writes in `lim`, each in the frame below its return address or in another writable region. -/
def tailOk (fsz : Nat) (A : Cut) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  A.rs[0]? == some (17, fsz + 8) && decide ((⟨0, fsz, 8, .var 16⟩ : Write) ∈ A.words) &&
  (match Sy.reg .rsp with
    | some (.ptr r o) => r == 0 && o == ((fsz : Nat) : Int)
    | _ => false) &&
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => Sy.reg q == some (.var q.idx)) &&
  writesWithin Sy lim &&
  lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ fsz)) ||
    (q.1 != 0 && !A.ro.contains q.1 && decide (q.2.2 ≤ sizeAt A q.1)))

/-- **A tail-call leaf**: the machine at the callee's label, RSP and the return address the entry's,
the callee-saved registers the entry's, memory changed only in the cut's frame, the leaf's ranges,
the outer memory and where the entry had no data memory. -/
theorem At2.tail {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz Out H c P g st) (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hok : tailOk fsz c.toCut Sy lim = true) :
    rspOf st'.data = rspOf m0 ∧ retOf st'.data = retOf m0 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem
        (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨ H g q ∨ Out q ∨ Unm m0 q) := by
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hrs, hrw⟩, hsp⟩, hcs⟩, hw⟩, hlim⟩ := hok
  have hk := hm.kept_ro hA.wf
  have hb0 : (c.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hbase : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := hA.fixed.base
  have hnw := hA.wf.noWrap 0 _ _ hb0
  have hrsp : rspOf st'.data = rspOf m0 := by
    split at hsp
    · rename_i r o h
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      obtain ⟨rfl, rfl⟩ := hsp
      rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
      show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 ((fsz : Nat) : Int) = _
      rw [Env.base_eq hb0, BitVec.ofInt_natCast, hbase]
    · cases hsp
  have hso := hm.sameOutside_within hA.wf hw
  -- the return address's bytes: kept by the leaf, the cut's known word
  have hra : ∀ i < 8, st'.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) =
      some (byteOf (g 16) i) := by
    intro i hi
    have he : rspOf m0 + BitVec.ofNat 64 i = g 17 + BitVec.ofNat 64 (fsz + i) := by
      rw [← hbase, addr_add]
    have hout : ¬∃ p ∈ lim, ∃ b sz, (c.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ (g 17 + BitVec.ofNat 64 (fsz + i)).toNat ∧
        (g 17 + BitVec.ofNat 64 (fsz + i)).toNat < b.toNat + p.2.2 := by
      rintro ⟨q, hq, b, sz, hb, h1, h2⟩
      have hgt : (g 17 + BitVec.ofNat 64 (fsz + i)).toNat = (g 17).toNat + fsz + i := by
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      rcases hlim q hq with h | h
      · obtain ⟨h0, hhi⟩ := h
        rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        omega
      · obtain ⟨⟨h0, hro⟩, hsz⟩ := h
        rw [sizeAt_of (c := c.toCut) (g := g) hb] at hsz
        have hd := hA.wf.disjointOf q.1 0 b (g 17) sz (fsz + 8) hro h0 hb hb0
        have hnwq := hA.wf.noWrap q.1 b sz hb
        omega
    rw [he, hso _ hout]
    have hkn := hA.m.known ⟨0, fsz, 8, .var 16⟩ hrw i hi
    rw [Env.base_eq hb0] at hkn
    exact hkn
  have hw' : word st'.data.dmem (rspOf st'.data) = g 16 := by
    rw [hrsp]; exact ProverAsm.Bus.X64.Coarsen.word_of_bytes hra
  refine ⟨hrsp, ?_, ⟨fun q hq => ?_, hA.kept.trans hk⟩, ?_⟩
  · rw [retOf_eq_word, retOf_eq_word, hw', hA.fixed.ret]
  · rw [hm.regs q _ (hcs q (calleeSaved_mem hq))]
    exact hA.fixed.regs q
  · refine (hA.frame.trans hso).mono fun q h => ?_
    rcases h with (h | h | h | h) | h
    · exact .inl (inLim_append.mpr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (inLim_append.mpr (.inr h))

end

end

end ProverAsm.Commit.X64.Finish
