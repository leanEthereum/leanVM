module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Edge
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `spec_extend`: the entry

The entry cut from `SpecExtendPre` (`entry_at`); the count `n = (end - start) / 24` the code computes by
`(end - start) >> 3` times the inverse of `3` (`count_eq`); the heap at the entry, the buffer the old one with no
clone (`heap0`); a byte of the function's own stays as at the entry along the run (`kept_mine`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The inverse of `3` modulo `2^64`. -/
abbrev inv3 : Nat := 12297829382473034411

/-- **The count**: `(24 n >> 3) · 3⁻¹` is `n`, for `24 n < 2^64`. -/
theorem count_eq (n : Nat) (hn : 24 * n < 2 ^ 64) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 inv3) (BinOp.apply .shr .W64 (BitVec.ofNat 64 (24 * n))
      (BitVec.ofNat 64 3)) = BitVec.ofNat 64 n := by
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount, BitVec.setWidth_eq]
  have hs : ((BitVec.setWidth 8 3#64).toNat &&& shiftMask Width.W64) = 3 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [hs, BitVec.toNat_mul]
  have e2 : ((BitVec.ofNat 64 (24 * n)).ushiftRight 3).toNat = 3 * n := by
    rw [show (BitVec.ofNat 64 (24 * n)).ushiftRight 3 = BitVec.ofNat 64 (24 * n) >>> 3 from rfl,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ 3 = 8 from rfl]
    omega
  rw [e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := inv3) (by norm_num),
    show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl, show inv3 * (3 * n) = 2 ^ 64 * (2 * n) + n by unfold inv3; omega,
    Nat.mul_add_mod]

/-- A word of 8 bytes is a `usize`. -/
theorem usizeAt_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) :
    UsizeAt d a v := by
  have := usizeAt_of_bytes (d := d) (a := a) (x := BitVec.ofNat 64 v) fun i hi => by
    rw [WordAt.byte h hi, byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
      show 256 ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 96 []

theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 96, 104), (reg m0 .rdi, 24)] := by
  show [(g0 m0 17, 104), (g0 m0 5, 24)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 96 .rdi
  rw [h17, h5]

/-- **At the entry.** -/
theorem entry_at (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨hnwV, hstV, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 96) 104 := by unfold NoWrap; rw [hlo]; omega
  have hF : Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 96) 104 := apart_frame hC hstV
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    refine ⟨fun r bb n hb => ?_, fun r bb n hb => ?_, fun r r' bb bb' n n' _ hne hb hb' => ?_⟩
    · rw [entry_regions] at hb
      match r, hb with
      | 0, hb => cases hb; exact hfr
      | 1, hb => cases hb; exact hnwV
    · rw [entry_regions] at hb
      match r, hb with
      | 0, hb => cases hb; exact fun i hi => (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
      | 1, hb => cases hb; exact fun i hi => (vec_mine h hi).1
    · rw [entry_regions] at hb hb'
      match r, r', hb, hb' with
      | 0, 1, hb, hb' => cases hb; cases hb'; exact Or.symm hF
      | 1, 0, hb, hb' => cases hb; cases hb'; exact hF
      | 0, 0, _, _ => exact absurd rfl hne
      | 1, 1, _, _ => exact absurd rfl hne
  refine At2.entry2b (lw := []) (bd := []) hwf (fun w hw => by cases hw) (fun r bb n hr i hi => ?_)
    (fun q hq => by cases hq) h.2.1
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (bb, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (vec_mine h hi).not_out hC

/-- **The heap at the entry**: the old buffer, no clone, with room for the `n` forms. -/
theorem heap0 (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hroom : l + fs.length ≤ b.cap) :
    Heap rt σ0 b l fs m0 b [] m0 := by
  have hv := h.2.2.2.1
  have hrt := pre_rt h
  have hold : ∀ x ∈ b.block 24, x ∈ σ0.live ∧ Mapped m0.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧
      ∀ i < x.2, ¬σ0.own (x.1 + BitVec.ofNat 64 i) := fun x hx =>
    let hb := pre_blk h (List.mem_append_left _ hx)
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2⟩
  have hsingle : b.block 24 = [] ∨ b.block 24 = [(b.ptr, 24 * b.cap)] := by unfold Buf.block; split <;> simp
  simp only [Heap, List.flatMap_nil, List.append_nil]
  refine ⟨σ0, ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl (.inl h)⟩, hv, hroom, h.2.2.2.2.1,
    fun i hi => ?_, fun x => ?_, fun x hx => ?_, ?_, fun p hp => h.2.2.2.2.2.2.2.2.2.2.1 p ?_⟩
  · -- the old elements' bytes
    have hi' : i < 24 * l := by simpa [NativeRustcX64.bytesOf] using hi
    have hc : 0 < b.cap := by have := hv.2.2.2.1; omega
    obtain ⟨-, hm, -, -⟩ := hold _ (buf_block_mem hc)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by have := hv.2.2.2.1; simp only; omega))
    have hget : ∀ j (hj : j < (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l)).length),
        (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l))[j] = (m0.dmem.get? (b.ptr + BitVec.ofNat 64 j)).getD 0 := by
      simp [NativeRustcX64.bytesOf]
    rw [hget i hi, hy]
    rfl
  · constructor
    · intro hx
      by_cases ho : x ∈ b.block 24
      · exact .inr ho
      · exact .inl ⟨hx, ho⟩
    · rintro (⟨hx, -⟩ | hx)
      · exact hx
      · exact (hold x hx).1
  · obtain ⟨-, hm, hnw, hno⟩ := hold x hx
    exact ⟨hm, hnw, fun i hi => ⟨.inl (.inr ⟨x, hx, inRange_add hi⟩), hno i hi⟩⟩
  · rcases hsingle with h0 | h1
    · rw [h0]; exact List.Pairwise.nil
    · rw [h1]; exact List.pairwise_singleton _ _
  · obtain ⟨r, hr, hin⟩ := hp
    exact ⟨r, by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self .., hin⟩

/-- **A byte of the function's own stays as at the entry** at a cut whose first regions are the frame and the
`Vec` and whose dirty ranges are on those or on born regions: off the `Vec`, it is none of them. -/
theorem kept_mine (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) c P g st) (hc : Std c = true)
    (hd : c.dirty.all (fun q => (q.1 == 0 || q.1 == 1 || c.born.contains q.1) &&
      decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true)
    {a : BitVec 64} (ha : Mine [] (σX σ0 b) S m0 a) (hv : ¬InRange (reg m0 .rdi) 24 a) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨h17, h5, -, -⟩ := base0 hA
  refine hA.frame a fun hR => ?_
  rcases hR with ⟨q, hq, bb, sz, hb, h1, h2⟩ | hH | hO | hU
  · have hq' := List.all_eq_true.mp hd q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem,
      decide_eq_true_eq] at hq'
    obtain ⟨(h0 | h1') | hborn, hsz⟩ := hq'
    · have hb' : (c.regions g)[0]? = some (bb, sz) := by rw [← h0]; exact hb
      rw [region_get hc (by decide)] at hb'
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h17, hlo] at h1 h2
      have hsz' : q.2.2 ≤ 104 := by rw [sizeAt_of (c := c.toCut) (g := g) hb] at hsz; exact hsz
      exact ha.2.2.1 (frame_stack hC (by omega) (by omega))
    · have hb' : (c.regions g)[1]? = some (bb, sz) := by rw [← h1']; exact hb
      rw [region_get hc (by decide)] at hb'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hsz' := sizeAt_of (c := c.toCut) (g := g) hb
      rw [hsz'] at hsz
      obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
      have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
      rw [h5] at h1 h2
      exact hv ((inRange_iff hnwV').mpr ⟨by omega, by omega⟩)
    · have hlt := regions_lt (B := c.toCut) (g' := g) hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (a := a) (b := bb) (n := sz) (by omega) (by
        have := sizeAt_of (c := c.toCut) (g := g) hb; omega)
      rcases hA.born q.1 hborn bb sz hb i hi with ho | hn
      · exact ha.not_out hC ho
      · have := ha.1; rw [hn] at this; cases this
  · exact hH.elim ha.2.1 ha.not_unm
  · exact ha.not_out hC hO
  · exact ha.not_unm hU

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
