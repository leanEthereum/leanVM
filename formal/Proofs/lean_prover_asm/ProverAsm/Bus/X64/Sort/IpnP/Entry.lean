module

public import ProverAsm.Bus.X64.Sort.IpnP.Facts

/-!
# `ipnsort<(usize, Placement)>`: the entry and the tail call

`entry_step`: from the entry to `c0`. `tail_done`: a run short of the slice tail-calls `quicksort` with no ancestor
pivot and the limit `2 ⌊log₂ n⌋`, at most `127` (`lim_le`); its return is the function's.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- The order. -/
abbrev Le (x y : T) : Prop := x.2.2 ≤ y.2.2

theorem lim_small : ∀ j < 64, (BinOp.apply .xor .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 j))
    (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 127 := by decide

theorem lim_le [Kraken.Labels] (E : Env) : (limS.eval E).toNat % 2 ^ 32 ≤ 127 := by
  have key : ∀ c : BitVec 64, c.toNat < 64 →
      (BinOp.apply .xor .W32 (BinOp.apply .add .W32 c c) (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 127 := fun c hc => by
    have := lim_small c.toNat hc
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine key _ ?_
  show (UnOp.apply .clz .W64 (BinOp.apply .or .W64 (E.vars 4) (BitVec.ofNat 64 1))).toNat < 64
  simp only [UnOp.apply, BinOp.apply, low_W64, ext_W64]
  have hne : E.vars 4 ||| BitVec.ofNat 64 1 ≠ 0#64 := fun h => by
    have := congrArg (fun x => x.getLsbD 0) h
    simp at this
  have := BitVec.clz_lt_iff_ne_zero.2 hne
  rw [BitVec.lt_def] at this
  simpa using this

/-- No byte lies in ranges that are empty. -/
theorem noLim [Kraken.Labels] {env : Env} {a : BitVec 64} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q.2.2 ≤ q.2.1) : ¬InLim env l a := fun ⟨q, hq, _, _, _, h1, h2⟩ => by
  have := hl q hq; omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- The precondition. -/
abbrev Pre (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : Prop :=
  SortPre rt S σ TripleAt 24 21 xs m0

/-- Where a run ends. -/
abbrev DoneP (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : MachineState → Prop :=
  Done rt S σ TripleAt 24 (List.Pairwise Le) xs m0

/-- A cut of the function. -/
abbrev AtP (k : Nat) (S : Nat) (xs : List T) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 0 (Out S 0 m0) (Hs m0 24 xs.length) c P g st

/-- The slice, the one area the cuts' regions lie in. -/
theorem slice_area (hpre : Pre rt S σ xs m0) :
    ∀ x ∈ [(reg m0 .rdi, 24 * xs.length)], OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := fun x hx => by
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨(slice_facts hpre).1, elems_mapped hpre.2.1⟩

/-- **The scan's facts across a leaf** that writes nothing. -/
theorem base_leaf (hpre : Pre rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 8))
    (hb : Base rt σ xs m0 st.data) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) : Base rt σ xs m0 st'.data := by
  obtain ⟨hdf, hinv, hv⟩ := hb
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) tripleAt_local hA hrs0 hm hw rfl hinv rfl hv
  exact ⟨hm.df.trans hdf, hinv', hv'⟩

/-- **The tail call of `quicksort`** from a scan leaf, the slice as it was: the function's return. -/
theorem tail_done (hq : QuicksortSpec quicksortLabel rt S TripleAt 24 Le 127) (hpre : Pre rt S σ xs m0)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 8)) (hd : c.dirty = [(0, 0, 0)])
    (hb : Base rt σ xs m0 st.data) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Kraken.label! quicksortLabel) (hok : ProverAsm.Commit.X64.Finish.tailOk 0 c.toCut Sy [] = true)
    (hw : writesWithin Sy [] = true)
    (hregs : Sy.reg .rdi = some (.var 5) ∧ Sy.reg .rsi = some (.var 4) ∧ Sy.reg .rdx = some (.lit 0) ∧
      Sy.reg .rcx = some limS) :
    Eventually (step1 Host.exe) (DoneP rt S σ xs m0) st' := by
  obtain ⟨hrsp, hret, hsv, hso⟩ := ProverAsm.Commit.X64.Finish.At2.tail hA hm hok
  obtain ⟨hdf, hinv, hv⟩ := base_leaf hpre hA hrs0 hb hm hw
  have hk : Kept m0.dmem st'.data.dmem := hsv.2
  have hrdi : reg st'.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hregs.1).trans (hA.fixed.regs .rdi)
  have hrsi : reg st'.data .rsi = reg m0 .rsi := (hm.regs .rsi _ hregs.2.1).trans (hA.fixed.regs .rsi)
  have hrdx : reg st'.data .rdx = 0 := hm.regs .rdx _ hregs.2.2.1
  have hso' : SameOutside m0.dmem st'.data.dmem (Before S 24 xs.length m0) := hso.mono fun a h => by
    rcases h with h | h | h | h
    · rw [hd] at h; exact absurd h (noLim (by decide))
    · exact .inr (.inl h)
    · refine .inl ?_
      unfold Out at h; unfold scratch; rwa [Nat.sub_zero] at h
    · exact .inr (.inr h)
  have hpre0 : SortPre rt S σ TripleAt 24 0 xs m0 := ⟨hpre.1, hpre.2.1, hpre.2.2.1, Nat.zero_le _, hpre.2.2.2.2⟩
  have hP : QuicksortPre rt S σ TripleAt 24 Le 127 xs st'.data :=
    ⟨tail_pre hpre0 hrsp hk hso' hinv hv hrdi hrsi hdf, .inl hrdx, fun h => absurd hrdx h,
      by rw [show reg st'.data .rcx = _ from hm.regs .rcx _ hregs.2.2.2]; exact lim_le _⟩
  have := hq σ xs st'.data hP
  obtain ⟨d1, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono this fun st h => ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨h1.trans hret, h2.trans (by rw [hrsp]), tail_post hpre hrsp hsv hso' hinv hrdi h3⟩
  · exact .inr h

/-! ## The entry -/

/-- **From the entry**: `c0`, the first two elements a region. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtP k S xs m0 c0 (PC0 rt σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (Nat.zero_le S)
  have hn := hpre.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 0 5 = reg m0 .rdi := g0_reg .rdi
  refine .done _ ⟨_, hA.next (B := c0) hm hpc (σ := []) (p := 1) (lim := []) okE
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by show some (g0 m0 0 17, 8) = _; rw [g0_17]) rfl
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => by
      rw [List.mem_singleton.1 hq]
      show g0 m0 0 5 = g0 m0 0 5 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by decide))) .inr)
    (base_leaf hpre hA rfl ⟨hA.p, hpre.1.2.1, hpre.2.1⟩ hm wwE)⟩
  · have hr2 := regions_lt (B := c0.toCut) hb
    obtain rfl : r = 1 := by simp [c0] at hr2; omega
    have hb' : (some (g0 m0 0 5, 48) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e5, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨by decide, _, List.mem_singleton_self _, 0, by omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := c0.toCut) hb
    have h2 := regions_lt (B := c0.toCut) hb2
    simp [c0] at h1 h2
    omega

end

end

end ProverAsm.Bus.X64.Sort.IpnP
