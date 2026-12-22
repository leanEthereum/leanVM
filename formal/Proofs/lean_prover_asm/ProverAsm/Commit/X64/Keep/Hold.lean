module

public import ProverAsm.Commit.X64.Keep.Call
public import ProverAsm.Commit.X64.Keep.Builder

/-!
# What the fragment holds across its steps

The values the fragment computes before its loop: the codeword's log and the lane blocks (`codeLogOf`,
`nLanesOf`) in the ghosts (`GhostN`), the builder `new` returns (`builder0`, `BuilderK`) and the table
`standard` returns (`NttK`), each a frame slot with its heap buffers handed out along the fragment.

A slot and its buffers keep their bytes across a change of memory that writes only other frame bytes, the
runtime's memory, the stack below the frame and what was not data memory (`same_on`); so the builder and the
table survive each walk and each runtime call (`BuilderK.same`, `NttK.same`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels]

/-- The message's lane blocks at the start `m0`: its words over `2^(log_n - 6)`. -/
def nLanesOf (m0 : MachineData) : Nat := proveCommitLoc.msgLen m0 / 2 ^ (proveCommitLoc.logN m0 - 6)

/-- The codeword's log at the start, `log_n - 6 + log_inv_rate`. -/
def codeLogOf (m0 : MachineData) : Nat := proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0

/-- The builder `new` returns: `2^N` leaves, rows of `rowWordsOf n_lanes` words, `n_lanes` data words, 64 leaf
words. -/
def builder0 (lanes : Nat) (m0 : MachineData) : Builder :=
  Builder.new (2 ^ codeLogOf m0) (rowWordsOf (nLanesOf m0)) (nLanesOf m0) 64 lanes

/-- The ghosts from `new` on: the live-ins as at the start, the codeword's log (29), `n_lanes` (32),
`row_words` (33). -/
def GhostN (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  (∀ j, 18 ≤ j → j < 29 → g j = startG m0 j) ∧ g 29 = BitVec.ofNat 64 (codeLogOf m0) ∧
    g 32 = BitVec.ofNat 64 (nLanesOf m0) ∧ g 33 = BitVec.ofNat 64 (rowWordsOf (nLanesOf m0))

/-- **The builder** of `builder0` at `1344(%rsp)`, its buffers handed out along the fragment, at `σ` in `d`. -/
def BuilderK (σ0 : RtState) (lanes : Nat) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  ∃ np up ups, BuilderAt d.dmem (frameAt m0 1344) lanes (builder0 lanes m0) np up ups none ∧
    ∀ r ∈ (builderRegions (frameAt m0 1344) np up ups none (builder0 lanes m0)).tail, 0 < r.2 →
      FreshK σ0 σ m0 r d

/-- **The table** of `standard(N)` at `1712(%rsp)`, its two buffers handed out along the fragment. -/
def NttK (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) : Prop :=
  ∃ ev tb, NttAt d.dmem (frameAt m0 1712) ev tb (codeLogOf m0) ∧
    ∀ r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)], 0 < r.2 →
      FreshK σ0 σ m0 r d

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A block handed out along the fragment stays one: live at a later `σ'`, data memory kept. -/
theorem FreshK.keep {σ σ' : RtState} {b : BitVec 64 × Nat} {d d' : MachineData} (h : FreshK σ0 σ m0 b d)
    (hl : b ∈ σ'.live) (hk : Kept d.dmem d'.dmem) : FreshK σ0 σ' m0 b d' :=
  ⟨hl, h.2.1, fun i hi => hk _ (h.2.2.1 i hi), h.2.2.2.1, h.2.2.2.2⟩

/-- What a change of memory from `d` may write, as `same_on` takes it: frame bytes outside the slot `o` of `n`
bytes, the runtime's memory at `σ`, the stack below the frame, what was not data memory. -/
def Writes (S : Nat) (m0 : MachineData) (o n : Nat) (σ : RtState) (d : MachineData) (a : BitVec 64) : Prop :=
  (Fragment.InFrag m0 2888 a ∧ ¬ InRange (frameAt m0 o) n a) ∨ σ.own a ∨
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a ∨ (d.dmem.get? a).isNone

/-- **The callees' return slot** is a frame byte outside the slot `o`. -/
theorem writes_ret (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n : Nat} (hon : o + n ≤ 2888)
    {σ : RtState} {d : MachineData} {a : BitVec 64}
    (ha : (rspOf m0).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) : Writes S m0 o n σ d a := by
  have hF := h.2.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  refine .inl ⟨hF.inFrag_iff.mpr ⟨ha.1, by omega⟩, fun hs => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have h1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [h1]; omega), h1] at hs
  omega

/-- **Another frame slot** `o'` of `n'` bytes, apart from the slot `o`, is frame bytes outside it. -/
theorem writes_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o n o' n' : Nat}
    (hon : o + n ≤ 2888) (ho'n' : o' + n' ≤ 2888) (hap : o + n ≤ o' ∨ o' + n' ≤ o) {σ : RtState}
    {d : MachineData} {a : BitVec 64} (ha : InRange (frameAt m0 o') n' a) : Writes S m0 o n σ d a := by
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  refine .inl ⟨hF.inFrag_slot ho'n' ha, fun hs => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hs
  have hn' : 0 < n' := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h1 : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have h2 : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [h1]; omega), h1] at hs
  rw [inRange_iff (by rw [h2]; omega), h2] at ha
  omega

/-- **A slot and its buffers keep their bytes**: the slot `o` of `n` bytes of the frame and blocks handed out
along the fragment, live at `σ`, across a change of memory that writes only `Writes`. -/
theorem same_on (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σ : RtState}
    {d d' : MachineData} (hrt : RtK rt σ0 T sc m0 σ d) (hk0 : Kept m0.dmem d.dmem) {o n : Nat}
    (hon : o + n ≤ 2888) {bufs : List (BitVec 64 × Nat)} (hb : ∀ r ∈ bufs, 0 < r.2 → FreshK σ0 σ m0 r d)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Writes S m0 o n σ d a)
    {a : BitVec 64} (ha : InRange (frameAt m0 o) n a ∨ ∃ r ∈ bufs, InRange r.1 r.2 a) :
    d'.dmem.get? a = d.dmem.get? a := by
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  refine hs a fun hw => ?_
  rcases ha with ha | ⟨r, hr, ha⟩
  · have hf := hF.inFrag_slot hon ha
    rcases hW a hw with ⟨-, hn⟩ | hw | hw | hw
    · exact hn ha
    · exact hF.not_own hstk hS (X := fun _ => False) (fun _ h => h.elim)
        (fun a h => (hrt.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) hf hw
    · exact hF.not_below hstk hf hw
    · have := hk0 _ (hF.isSome hstk hS hf)
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  · have hpos : 0 < r.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hfr := hb r hr hpos
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfr.2.2.2.1 ha
    have hown := hfr.2.2.2.2 i hi
    -- a byte of the block was the runtime's or not data memory at the start
    have notMapped : ¬ (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome ∨ σ0.own (r.1 + BitVec.ofNat 64 i) :=
      hown.elim .inr fun u => .inl fun hs => by
        unfold Unm at u
        rw [Option.isNone_iff_eq_none.mp u] at hs
        cases hs
    rcases hW _ hw with ⟨hf, -⟩ | hw | hw | hw
    · rcases notMapped with hm | ho
      · exact hm (hF.isSome hstk hS hf)
      · exact (hF.byte hf).1 ho
    · exact hrt.2.1.1 r hfr.1 i hi hw
    · -- the stack below the frame was data memory and none of the runtime's
      have hsr : scratchRet m0 S (r.1 + BitVec.ofNat 64 i) := by
        have hsub := Fragment.sub_toNat hstk.1
        have hl := (rspOf m0).isLt
        have hS0 := hstk.1
        have h8 := hstk.2.1
        unfold scratchRet
        rw [inRange_iff (by rw [hsub]; omega), hsub] at hw
        rw [inRange_iff (by rw [hsub]; omega), hsub]
        omega
      rcases notMapped with hm | ho
      · obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by
          have hsub := Fragment.sub_toNat hstk.1
          have := hstk.2.1
          have := hstk.1
          unfold NoWrap; rw [hsub]; omega) hsr
        exact hm (he ▸ hstk.2.2 j hj)
      · exact h.2.2.2.1.2.2.2.1 _ hsr ho
    · have := hfr.2.2.1 i hi
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this

end

end

end ProverAsm.Commit.X64.Keep
