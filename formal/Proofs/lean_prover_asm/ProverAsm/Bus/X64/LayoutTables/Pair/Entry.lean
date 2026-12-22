module

public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair

/-!
# `pair`: the entry and `push`'s `grow_one`

The entry cut from `PairPre` (`entry_at`): the frame, the `Flushes` with its six words as memory holds
them, the moved `Vec`s. The walk reads `push`'s length and capacity; when they differ it jumps to `j1`,
else it calls `grow_one` on `push`, which returns to `j1` (`entry_step`). At `j1` the heap holds the
old elements (`PJ1`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FlushesPair
open ProverAsm.Statement.TranscriptTier (stackRegion)

set_option Elab.async false

@[expose] public section

/-- A test of `cmp` with `jne`: the branch is not taken when the two values are equal. -/
theorem eq_cond [Kraken.Labels] {env : Env} {x y : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 x y).not.eval env = b) : b = false ↔ x.eval env = y.eval env := by
  rw [← h]
  simp [SBool.eval, CmpOp.apply, low]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 []

theorem fixed_g0 : Fixed m0 48 (g0 m0) :=
  ⟨fun r => (entryG_low (by cases r <;> decide)).trans (fixedG_reg m0 48 r), entryG_low (by decide),
    by show entryG m0 48 [] 17 + _ = _; rw [entryG_low (by decide)]; exact BitVec.sub_add_cancel _ _⟩

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 48), (g0 m0 4, 24), (g0 m0 3, 24)] = _
  rw [show g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 by rw [← fixed_g0.base, BitVec.add_sub_cancel],
    show g0 m0 5 = reg m0 .rdi from fixed_g0.regs .rdi, show g0 m0 4 = reg m0 .rsi from fixed_g0.regs .rsi,
    show g0 m0 3 = reg m0 .rdx from fixed_g0.regs .rdx]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hmine : ∀ x ∈ (entry.envAt k (g0 m0) m0).regions, ∀ i < x.2, Mine σ0 bP bL S m0 (x.1 + BitVec.ofNat 64 i) :=
    fun x hx i hi => by
      obtain ⟨r, hr⟩ := List.getElem?_of_mem hx
      exact region_mine hpre hS fixed_g0 hr (fun q hq => rs_fixed (c := entry) (by decide) hq) hi
  refine wfro_of (fun x hx => ?_) (fun x hx i hi => (hmine x hx i hi).1) ?_
  · rw [entry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · show _ + 56 ≤ 2 ^ 64; rw [h48]; omega
    · exact (arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)).2.1
    · exact (arg_facts (r := (reg m0 .rsi, 24)) hpre (by simp)).2.1
    · exact (arg_facts (r := (reg m0 .rdx, 24)) hpre (by simp)).2.1
  · rw [entry_regions]
    obtain ⟨-, hpw⟩ := pre_disjoint hpre
    have hfr : ∀ r ∈ [(reg m0 .rdi, 48), (reg m0 .rsi, 24), (reg m0 .rdx, 24)],
        Apart (rspOf m0 - BitVec.ofNat 64 48) 56 r.1 r.2 := fun r hr => by
      have h := (arg_facts hpre hr).2.2.1
      unfold stackRegion at h
      unfold Apart at h ⊢
      simp only at h ⊢
      rw [rsp_sub hS0] at h
      rw [h48]
      omega
    exact List.Pairwise.cons (fun y hy => hfr y hy)
      (List.Pairwise.sublist (List.sublist_append_left _ (stackRegion m0 S :: old bP bL)) hpw)

/-- **The `Flushes`' words at the entry**, as loads of an environment on the entry's memory with the
`Flushes` at region 1. -/
theorem hdr_loads (hpre : PairPre rt S σ0 bP bL lP lL m0) {env : Env} (hm : env.mem0 = m0.dmem)
    (hb : env.base 1 = reg m0 .rdi) :
    env.load 1 0 8 = BitVec.ofNat 64 bP.cap ∧ env.load 1 8 8 = bP.ptr ∧
      env.load 1 16 8 = BitVec.ofNat 64 lP ∧ env.load 1 24 8 = BitVec.ofNat 64 bL.cap ∧
      env.load 1 32 8 = bL.ptr ∧ env.load 1 40 8 = BitVec.ofNat 64 lL := by
  obtain ⟨-, -, ⟨hP0, hP8, hP16, -⟩, ⟨hL0, hL8, hL16, -⟩, -⟩ := hpre
  have hw : ∀ {o n : Nat}, UsizeAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n →
      env.load 1 o 8 = BitVec.ofNat 64 n := fun h => by
    rw [load_word (by rw [hm, hb]; exact usize_mapped h), hm, hb]
    exact word_of_usizeAt h
  have h0 : reg m0 .rdi = reg m0 .rdi + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [h0] at hP0
  simp only [off] at hP8 hP16 hL0 hL8 hL16
  rw [addr_add] at hL8 hL16
  refine ⟨hw hP0, ?_, hw hP16, hw hL0, ?_, hw hL16⟩
  · rw [hw hP8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hw hL8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **At the entry.** -/
theorem entry_at (hpre : PairPre rt S σ0 bP bL lP lL m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  refine At2.entry2 (entry_wf hpre hS) (fun w hw i hi => ?_)
    (fun r b n hr i hi => (region_mine (k := k) (c := entry) (d := m0) hpre hS fixed_g0 hr
      (fun q hq => rs_fixed (c := entry) (by decide) hq) hi).2) hpre.2.1
  simp only [hdrW, List.mem_map, List.mem_range] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  simp only at hi ⊢
  have hb : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi := by
    rw [Env.base_eq (show (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 48) by
      rw [entry_regions]; rfl)]
  have hm := (arg_mine (r := (reg m0 .rdi, 48)) hpre (by simp) (i := 8 * j + i) (by simp only; omega)).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
  show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 (8 * j + i)) =
    some (byteOf ((entry.envAt k (g0 m0) m0).load 1 (8 * j) 8) i)
  rw [byteOf_load hi le_rfl, hb]
  show m0.dmem.get? _ = some ((m0.dmem.get? _).getD 0)
  rw [hy]
  rfl

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The ghosts `push`'s `jne` gives `j1`: the `Flushes`' words at the entry. -/
def σJ1 : List (Nat × Sym) :=
  [(20, .load 1 0 8), (21, .load 1 8 8), (22, .load 1 16 8), (24, .load 1 24 8), (25, .load 1 32 8),
    (26, .load 1 40 8)]

omit [Host] in
/-- **The edge of `push`'s `jne`** to `j1`. -/
theorem jne_edge : edgeOk2 σJ1 entry j1 4 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

/-- The ghosts `grow_one`'s return gives `j1`. -/
def σJ1c : List (Nat × Sym) := [(22, .load 1 16 8), (24, .load 1 24 8), (25, .load 1 32 8), (26, .load 1 40 8)]

omit [Host] in
/-- **The edge of `push`'s `grow_one`** to `j1`: its capacity and pointer (20, 21) read back from the
`Flushes`. -/
theorem call_edge :
    callOk2 σJ1c [] [(1, 0, 20), (1, 8, 21)] entry j1 4 wEntry.S1 [(0, 0, 48)] [(1, 0, 16)] [] = true := by
  decide +kernel

/-- **From the entry to `j1`**: `push`'s length and capacity read, `grow_one` on `push` when they are
equal. -/
theorem entry_step (hp : Placed code k)
    (hgrow : Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt Sg) (hSg : Sg + 48 ≤ S)
    (hpre : PairPre rt S σ0 bP bL lP lL m0) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 48 (Out σ0 bP bL S m0) (Hp σ0 bP bL m0) j1 (PJ1 rt σ0 bP bL lP lL m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 48 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, hdf, hvP, hvL, -⟩ := id hpre
  have hr1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 48) := by rw [entry_regions]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rdi := Env.base_eq hr1
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := hdr_loads (env := entry.envAt k (g0 m0) m0) hpre rfl hb1
  have hcP : bP.cap < 2 ^ 64 := by have := hvP.2.2.2.2.1; omega
  have hcL : bL.cap < 2 ^ 64 := by have := hvL.2.2.2.2.1; omega
  have hlP : lP < 2 ^ 64 := hvP.2.2.1.1
  have hlL : lL < 2 ^ 64 := hvL.2.2.1.1
  have hlePL : lP ≤ bP.cap ∧ lL ≤ bL.cap := ⟨hvP.2.2.2.1, hvL.2.2.2.1⟩
  have hn : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hbufL : (⟨(BitVec.ofNat 64 bL.cap).toNat, bL.ptr⟩ : Buf) = bL := by rw [hn hcL]
  have hbufP : (⟨(BitVec.ofNat 64 bP.cap).toNat, bP.ptr⟩ : Buf) = bP := by rw [hn hcP]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `jne` taken: the length below the capacity
    have hne : lP ≠ bP.cap := fun he => by
      have := (eq_cond hc.1).mpr (by
        show (entry.envAt k (g0 m0) m0).load 1 16 8 = (entry.envAt k (g0 m0) m0).load 1 0 8
        rw [w16, w0, he])
      cases this
    refine .done _ (.inr ⟨_, hA.next (B := j1) hm hpc jne_edge (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hm.df.trans hdf, ?_, ?_, ?_, ?_, ?_⟩⟩)
    · show ((entry.envAt k (g0 m0) m0).load 1 16 8).toNat = lP
      rw [w16, hn hlP]
    · show lP < ((entry.envAt k (g0 m0) m0).load 1 0 8).toNat
      rw [w0, hn hcP]
      omega
    · show ((entry.envAt k (g0 m0) m0).load 1 40 8).toNat = lL
      rw [w40, hn hlL]
    · show lL ≤ ((entry.envAt k (g0 m0) m0).load 1 24 8).toNat
      rw [w24, hn hcL]
      exact hlePL.2
    · show Heap rt σ0 bP bL m0 ⟨((entry.envAt k (g0 m0) m0).load 1 0 8).toNat, (entry.envAt k (g0 m0) m0).load 1 8 8⟩
        ⟨((entry.envAt k (g0 m0) m0).load 1 24 8).toNat, (entry.envAt k (g0 m0) m0).load 1 32 8⟩ _ _ st'.data
      rw [w0, w8, w24, w32, hbufP, hbufL]
      exact heap_leaf hpre hS hA hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel) (heap_entry hpre)
  · -- `grow_one` on `push`, full
    have heq : lP = bP.cap := by
      have h := (eq_cond hc.1).mp rfl
      change (entry.envAt k (g0 m0) m0).load 1 16 8 = (entry.envAt k (g0 m0) m0).load 1 0 8 at h
      rw [w16, w0] at h
      have := congrArg BitVec.toNat h
      rwa [hn hlP, hn hcP] at this
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show (entry.envAt k (g0 m0) m0).regions[0]? =
        some (rspOf m0 - BitVec.ofNat 64 48, 56) by rw [entry_regions]; rfl)]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 1 + BitVec.ofInt 64 0 = _
      rw [hb1]
      rfl
    obtain ⟨σ, hrt, hperm, hcP', hcL'⟩ :=
      heap_leaf hpre hS hA hm (lim := [(0, 0, 48)]) (by decide +kernel) (by decide +kernel) (heap_entry hpre)
    -- the header, as at the entry
    have hreg1 : (entry.regions (g0 m0))[1]? = some (reg m0 .rdi, 48) := hr1
    have u0 := usize_kept hA hm (lim := [(0, 0, 48)]) (by decide +kernel) hreg1 (o := 0) (by decide)
      (by decide +kernel) (by rw [BitVec.add_zero]; exact hvP.1)
    have u8 := usize_kept hA hm (lim := [(0, 0, 48)]) (by decide +kernel) hreg1 (o := 8) (by decide)
      (by decide +kernel) hvP.2.1
    have hraw : Statement.RawVec.RawVecAt st1.data.dmem (reg st1.data .rdi) ⟨BitVec.ofNat 64 bP.cap, bP.ptr⟩ := by
      rw [hrdi]
      refine ⟨?_, ?_⟩
      · rw [hn hcP]; exact wordAt_of_usizeAt u0
      · rw [show reg m0 .rdi + BitVec.ofNat 64 0 + 8#64 = reg m0 .rdi + BitVec.ofNat 64 8 by
          rw [BitVec.add_zero]]
        exact wordAt_of_usizeAt u8
    refine Eventually.mono (At2.callS hA hm hpc (hgrow σ ⟨BitVec.ofNat 64 bP.cap, bP.ptr⟩)
      (grow_pre hpre hSg hrsp hk1 (hm.df.trans hdf) hrt (o := 0) (by decide) hrdi hcP' hraw) rfl
      (σ := σJ1c) (res := []) (resM := [(1, 0, 20), (1, 8, 21)]) (p := 4) (lim := [(0, 0, 48)])
      (clim := [(1, 0, 16)]) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sg a ∨ InRegions (bP.block 24) a ∨
        (st1.data.dmem.get? a).isNone) call_edge ?_) fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
    intro st2 hpost
    have hfull : (NativeRustcX64.bytesOf m0.dmem bP.ptr (24 * lP)).length = 24 * bP.cap := by
      simp [NativeRustcX64.bytesOf, heq]
    obtain ⟨σ', c', hcap', hpost', hrt', hperm', hc', ho', hraw', hdf'⟩ :=
      grow_post hpre hSg hrsp hk1 (o := 0) (by decide) hrdi hrt hperm hcP' hcL' hfull hpost
    have hmine : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) →
        ∀ i < n, Mine σ0 bP bL S m0 (b + BitVec.ofNat 64 i) := fun r b n hr i hi =>
      region_mine (k := k) (c := entry) (d := m0) hpre hS fixed_g0 hr
        (fun q hq => rs_fixed (c := entry) (by decide) hq) hi
    have hc'n : c'.cap < 2 ^ 64 := by have := hc'.1; omega
    have hw20 : word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 0) =
        BitVec.ofNat 64 c'.cap := by
      rw [hb1, ← hrdi, word_of_wordAt hraw'.1 (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hw21 : word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 8) = c'.ptr := by
      have := word_of_wordAt hraw'.2 (BitVec.isLt _)
      rw [hrdi, show reg m0 .rdi + BitVec.ofNat 64 0 + 8#64 = reg m0 .rdi + BitVec.ofNat 64 8 by
        rw [BitVec.add_zero]] at this
      rw [hb1, this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨callEff_grow hpre hSg hrsp hk1 hrt (fun x hx => (hcP'.2.2.2.2.1 x hx).2) hpost'
        (fun a h => by
          rw [hrdi] at h
          exact inLim_hdr hr1 (arg_facts (r := (reg m0 .rdi, 48)) hpre (by simp)).2.1 (by decide) h)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi => (hmine r b n hr i hi).call_apart hpre hSg hrsp hrt hcP'),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(1, 0, 20), (1, 8, 21)])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)),
      hdf', ?_, ?_, ?_, ?_, ?_⟩
    · show ((entry.envAt k (g0 m0) m0).load 1 16 8).toNat = lP
      rw [w16, hn hlP]
    · show lP < (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 0)).toNat
      rw [hw20, hn hc'n, hcap']
      omega
    · show ((entry.envAt k (g0 m0) m0).load 1 40 8).toNat = lL
      rw [w40, hn hlL]
    · show lL ≤ ((entry.envAt k (g0 m0) m0).load 1 24 8).toNat
      rw [w24, hn hcL]
      exact hlePL.2
    · show Heap rt σ0 bP bL m0
        ⟨(word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 0)).toNat,
          word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 1 + BitVec.ofNat 64 8)⟩
        ⟨((entry.envAt k (g0 m0) m0).load 1 24 8).toNat, (entry.envAt k (g0 m0) m0).load 1 32 8⟩ _ _ st2.data
      rw [hw20, hw21, w24, w32, hbufL, hn hc'n]
      exact ⟨σ', hrt', hperm', hc', ho'⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Pair
