module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Call

/-!
# `tables`' phase G: `Flushes::default()` and the first inline `prod`'s blocks

From `gC5` the code writes `Flushes::default()` at the frame's 280 (JUMP's `Flushes`, empty) and allocates the
key's buffer of `prod(b, v_pc, 0)` (`malloc(16)`, `gC5_step`); a null block stops at `handle_alloc_error`, a block
is region 10 at `gB1` (`gM1_step`). From `gB1` the code writes the key there and allocates the leaf (`malloc(544)`,
`gB1_step`), region 11 at `gB2` (`gM2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `Flushes::default()`'s shape: two empty `Vec<Vec<Form>>`s, capacity `0`, the dangling pointer `8`. -/
def flE : FlushesShape := ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩

/-- G's records from `Flushes::default()` to the first `pair`: JUMP's columns and JUMP's `Flushes`, empty. -/
abbrev rJ : GRecs := { named := true, fl := some {} }

/-- `Flushes::default()` at the frame's `o`: two empty `Vec<Vec<Form>>`s (capacity `0`, the dangling pointer
`8`). -/
def flWAt (o : Nat) : List Write :=
  [⟨0, o, 8, .lit 0⟩, ⟨0, o + 8, 8, .lit 8⟩, ⟨0, o + 16, 8, .lit 0⟩, ⟨0, o + 24, 8, .lit 0⟩, ⟨0, o + 32, 8, .lit 8⟩,
    ⟨0, o + 40, 8, .lit 0⟩]

theorem flW_eq : flW = flWAt 280 := rfl

/-- **`Flushes::default()` from its six words**, the leaf's at the frame's `o`. -/
theorem flushes_default [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {fr : BitVec 64} {sz : Nat} (hb0 : env.regions[0]? = some (fr, sz)) {o : Nat} (ho : o + 48 ≤ sz)
    (h : wroteAll Sy (flWAt o) = true) : FlushesAt d.dmem (off fr o) {} flE := by
  simp only [wroteAll, flWAt, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h0, h8, h16, h24, h32, h40⟩ := h
  have hu : ∀ o v, o + 8 ≤ sz → v < 2 ^ 64 → wrote Sy 0 o (.lit v) = true →
      UsizeAt d.dmem (fr + BitVec.ofNat 64 o) v := fun o v ho hv hw => by
    have := usize_leaf hm hb0 ho (wrote_spec hw)
    simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    exact this
  have e : ∀ o j, off (off fr o) j = fr + BitVec.ofNat 64 (o + j) := fun o j => by rw [off, off, addr_add]
  have e1 : ∀ o j l, off (off (off fr o) j) l = fr + BitVec.ofNat 64 (o + j + l) := fun o j l => by
    rw [off, e, addr_add]
  refine ⟨⟨⟨?_, ?_, ?_, le_refl _, by decide, by decide, by decide⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩,
    ⟨⟨?_, ?_, ?_, le_refl _, by decide, by decide, by decide⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩⟩
  · rw [off]; exact hu o 0 (by omega) (by decide) h0
  · rw [e]; exact hu (o + 8) 8 (by omega) (by decide) h8
  · rw [e]; exact hu (o + 16) 0 (by omega) (by decide) h16
  · rw [e]; exact hu (o + 24) 0 (by omega) (by decide) h24
  · rw [e1, show o + 24 + 8 = o + 32 by omega]; exact hu (o + 32) 8 (by omega) (by decide) h32
  · rw [e1, show o + 24 + 16 = o + 40 by omega]; exact hu (o + 40) 0 (by omega) (by decide) h40

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The facts with the `Flushes`**, `Flushes::default()` written at the frame's `r.fo`. -/
theorem GFacts.addFl {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d) (hr : r.fl = none)
    (hfl : FlushesAt d.dmem (off (fr0 m0) r.fo) {} flE) : GFacts rt σ0 m0 n { r with fl := some {} } pad g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, ⟨ht, hc, -, hl, hfs⟩⟩, hpad⟩ := h
  have hb : GShape.blocks { r with fl := some {} } { s with fl := flE } = GShape.blocks r s := by
    simp [GShape.blocks, hr, flE, FlushesShape.blocks, FormssShape.blocks, Buf.block]
  refine ⟨⟨hdf, hP, σ, { s with fl := flE }, hrt, ?_, ?_, ht, hc, fun f hf => ?_, hl, hfs⟩, hpad⟩
  · show σ.live.Perm (pad ++ (r.rb g ++ GShape.blocks _ _) ++ σ0.live)
    rw [hb]
    exact hperm
  · show ∀ x ∈ pad ++ (r.rb g ++ GShape.blocks _ _), _
    rw [hb]
    exact hnb
  · obtain rfl := Option.some.inj hf
    exact ⟨hfl, show 24 * 0 < 2 ^ 63 by decide, show 24 * 0 < 2 ^ 63 by decide⟩

/-- **`Flushes::default()` and `malloc(16)`**, from `gC5` to `gM1`: the key's buffer null or a new block. -/
theorem gC5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gC5 (GFacts rt σ0 m0 14 { named := true } []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gM1 (GMal rt σ0 m0 14 rJ [] 48 16) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGC5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gC5_regs
  have hA0 : Std0 gC5 = true := by decide
  have hun : (({ named := true } : GRecs).recs.all fun q => untouched wGC5.S0 0 q.1 q.2) = true := gC5_writes
  have hF := (GFacts.leaf hpre hS hA hA0 hm (callOk2_within gC5_call) (fun h => .inl h) hun (by decide)).addFl rfl
    (flushes_default hm (frame_region hA hA0) (by decide) (flW_eq ▸ gC5_fl))
  refine Eventually.mono (g_malloc (B := gM1) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ j hj b sz hb i hi => ?_) gC5_call (by decide) hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  have hj6 : j = 6 := by simpa [gC5, cutG] using hj
  subst hj6
  rw [show (gC5.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨_, List.mem_cons_self, inRange_add hi⟩

/-- **The key's buffer**, from `gM1` to `gB1`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM1 (GMal rt σ0 m0 14 rJ [] 48 16) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB1 (GFacts rt σ0 m0 14 rJ [(g' 48, 16)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM1) (B := gB1) (n := 14) (r := rJ) (pad := []) (j := 48) (sz := 16) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
        (hA.reP (P' := fun g d => GMal rt σ0 m0 14 rJ [] 48 16 g d ∧ True) ⟨hA.p, trivial⟩)
    hnz (fun s _ j hj b sz hb i hi => ?_) hm hpc gM1_edge gM1_within
  · rw [show gOf [] (gM1.envAt k g st.data) = g from funext fun _ => rfl] at h
    exact h.reP h.p.1
  have hj6 : j = 6 := by simpa [gM1, cutG] using hj
  subst hj6
  rw [show (gM1.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨_, List.mem_cons_self, inRange_add hi⟩

omit [Host] in
/-- A byte between offsets `o` and `hi ≤ sz` of a block of `sz` bytes is in the block. -/
theorem inLim_blk {o hi : Nat} {b : BitVec 64} {sz : Nat} (hnw : NoWrap b sz) {a : BitVec 64}
    (h1 : b.toNat + o ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) (hhi : hi ≤ sz) :
    InRange b sz a := (inRange_iff hnw).mpr ⟨by omega, by omega⟩

/-- A two-column key `[x, y]` in the ghosts 50, 51. -/
def Key2 (x y : Nat) (g : Nat → BitVec 64) : Prop := g 50 = BitVec.ofNat 64 x ∧ g 51 = BitVec.ofNat 64 y

/-- **The key and `malloc(544)`**, from `gB1` to `gM2`: the key `[min(b, v_pc), max(b, v_pc)]` in region 10 (ghosts
50, 51), the leaf null or a new block. -/
theorem gB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gB1 (GFacts rt σ0 m0 14 rJ [(g 48, 16)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM2
        (fun g d => GMal rt σ0 m0 14 rJ [(g 48, 16)] 49 544 g d ∧ Key2 6 13 g) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have h37 : g 37 = 6 := hA.p.1.2.1.2 6 (by omega)
  have h39 : g 39 = 13 := hA.p.1.2.1.2 8 (by omega)
  have hk : ∀ d2, Key2 6 13 (gC [(50, minV 37 39), (51, maxV 37 39)] [(.rax, 49)] [] (gB1.envAt k g st.data) d2) :=
      fun d2 => by
    have e37 : (gB1.envAt k g st.data).vars 37 = 6 := h37
    have e39 : (gB1.envAt k g st.data).vars 39 = 13 := h39
    refine ⟨?_, ?_⟩
    · show (minV 37 39).eval (gB1.envAt k g st.data) = 6
      simp only [minV, Sym.eval, SBool.eval, e37, e39]
      decide
    · show (maxV 37 39).eval (gB1.envAt k g st.data) = 13
      simp only [maxV, Sym.eval, SBool.eval, e37, e39]
      decide
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB1_regs
  have hA0 : Std0 gB1 = true := by decide
  have hun : (rJ.recs.all fun q => untouched wGB1.S0 0 q.1 q.2) = true := gB1_writes
  have h10 : (gB1.regions g)[10]? = some (g 48, 16) := rfl
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB1_call) (fun {a} h => by
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      · have hb' : (gB1.regions g)[10]? = some (b, sz) := hb
        rw [h10, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact .inr ⟨_, List.mem_singleton_self _,
          inLim_blk (hA.wf.noWrap 10 _ _ hb) h1 h2 (le_refl _)⟩) hun (by decide)
  refine g_malloc (B := gM2) (padF := fun g => [(g 48, 16)]) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) hA hm hpc hF (fun s _ j hj b sz hb i hi => ?_) gB1_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := Key2 6 13) hk
  have hj : j = 6 ∨ j = 10 := by simpa [gB1, cutG] using hj
  rcases hj with rfl | rfl
  · rw [show (gB1.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, inRange_add hi⟩
  · rw [h10, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), inRange_add hi⟩

/-- **The leaf**, from `gM2` to `gB2`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gM2 (fun g d => GMal rt σ0 m0 14 rJ [(g 48, 16)] 49 544 g d ∧ Key2 6 13 g) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB2
        (fun g d => GFacts rt σ0 m0 14 rJ [(g 48, 16), (g 49, 544)] g d ∧ Key2 6 13 g) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM2) (B := gB2) (n := 14) (r := rJ) (pad := [(g 48, 16)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rJ [(g 48, 16)] 49 544 g' d ∧ Key2 6 13 g') hA.p) hnz
        (fun s _ j hj b sz hb i hi => ?_) hm hpc gM2_edge gM2_within
  · rw [show gOf [] (gM2.envAt k g st.data) = g from funext fun _ => rfl] at h
    exact h.reP h.p
  have hj : j = 6 ∨ j = 10 := by simpa [gM2, cutG] using hj
  rcases hj with rfl | rfl
  · rw [show (gM2.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, inRange_add hi⟩
  · rw [show (gM2.regions g)[10]? = some (g 48, 16) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), inRange_add hi⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
