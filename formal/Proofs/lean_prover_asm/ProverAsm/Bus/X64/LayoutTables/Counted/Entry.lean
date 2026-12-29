module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Counted.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0

/-!
# `counted`'s closure: the entry

The entry cut from `CountedClosurePre` (`entry_at`) and the walk to `malloc(24·(n+3))` (`entry_step`): its leaf
reads the closure's and the counter's words into the ghosts 21 to 26 (`fix`); `n + 3` is at most `isize::MAX / 24`
(the suffix's `24·n` bytes do not wrap), so the size is `24·(n+3)` (`size_toNat`), nonzero.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.CountedClosure0

set_option Elab.async false

@[expose] public section

/-- The entry's leaf reads the closure's words into the ghosts 21, 22, 23 and the counter's into 24, 25, 26. -/
def loads : List (Nat × Sym) :=
  [(21, .load 2 0 8), (22, .load 2 8 8), (23, .load 2 16 8), (24, .load 3 0 8), (25, .load 3 8 8),
    (26, .load 3 16 8)]

/-- The ghosts' values: `prefix`, `suffix`, its length `n`, the counter's words. -/
def fix (m0 : MachineData) (p s : BitVec 64) (n : Nat) : List (Nat × BitVec 64) :=
  [(21, p), (22, s), (23, BitVec.ofNat 64 n), (24, word m0.dmem (off (reg m0 .rdx) 0)),
    (25, word m0.dmem (off (reg m0 .rdx) 8)), (26, word m0.dmem (off (reg m0 .rdx) 16))]

/-- **The size `malloc` gets**, `3·(8n + 24)`: `24·(n+3)`, for `n + 3 ≤ isize::MAX / 24`. -/
theorem size_toNat (x : BitVec 64) (hx : x.toNat + 3 ≤ 384307168202282325) :
    (x * 8#64 + 24#64 + (x * 8#64 + 24#64) * 2#64).toNat = 24 * (x.toNat + 3) := by
  have h1 : (x * 8#64).toNat = x.toNat * 8 := by
    rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (x * 8#64 + 24#64).toNat = x.toNat * 8 + 24 := by
    rw [BitVec.toNat_add, h1, show (24#64).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : ((x * 8#64 + 24#64) * 2#64).toNat = (x.toNat * 8 + 24) * 2 := by
    rw [BitVec.toNat_mul, h2, show (2#64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h2, h3, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The capacity**, `n + 3`, for `24·n < 2^64`. -/
theorem cap_toNat (x : BitVec 64) (hx : 24 * x.toNat < 2 ^ 64) : (3#64 + x).toNat = x.toNat + 3 := by
  rw [BitVec.toNat_add, show (3#64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem fix_ids (m0 : MachineData) (p s : BitVec 64) (n : Nat) :
    (fix m0 p s n).map (·.1) = [21, 22, 23, 24, 25, 26] := rfl

theorem sizeG_eval [Kraken.Labels] (env : Env) :
    sizeG.eval env = env.vars 23 * 8#64 + 24#64 + (env.vars 23 * 8#64 + 24#64) * 2#64 := by
  simp only [sizeG, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem capG_eval [Kraken.Labels] (env : Env) : capG.eval env = 3#64 + env.vars 23 := by
  simp only [capG, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {p s : BitVec 64}
  {pre suf : List FormRs} {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 144 labs

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 144, 152), (reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24),
        (gotAddr "malloc", 8)] := by
  show [(g0 m0 17, 152), (g0 m0 5, 24), (g0 m0 4, 24), (g0 m0 3, 24), (g0 m0 18, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 144 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 144 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 144 .rsi
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 144 .rdx
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  rw [h17, h5, h4, h3, h18]

/-- **The entry's environment is well formed**; the closure, the counter and the GOT slot read-only. -/
theorem entry_wf (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hmal).2.1
  have hapG : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hmal i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have m1 : (reg m0 .rdi, 24) ∈ rsA m0 := by simp [rsA]
  have m2 : (reg m0 .rsi, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .rdx, 24) ∈ rsA m0 := by simp [rsA]
  have hP : ∀ r ∈ rsA m0, r ∈ rsP m0 p s suf.length := fun r hr => List.mem_append_left _ hr
  have hnwR : ∀ r ∈ rsA m0, NoWrap r.1 r.2 := fun r hr => ((pre_rs h).1 r (hP r hr)).1
  have hF : ∀ r ∈ rsA m0, Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 144) 152 := fun r hr =>
    apart_frame hC ((pre_rs h).1 r (hP r hr)).2.1
  have hgR : Apart (gotAddr "malloc") 8 (reg m0 .rdi) 24 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) hj hmal hi he.symm
  have hpw := (pre_rs h).2
  simp only [rsP, rsA, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hpw
  have a12 := hpw.1 _ (.inl rfl)
  have a13 := hpw.1 _ (.inr (.inl rfl))
  have hlo := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 144) 152 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 144) 152 := fun i hi =>
    (frame_ok hC (frame_in hC (j := i) (by omega)).1 (frame_in hC (by omega)).2).1
  have hFG := apart_frame hC hapG
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR _ m1
    | 2, hb => cases hb; exact hnwR _ m2
    | 3, hb => cases hb; exact hnwR _ m3
    | 4, hb => cases hb; exact hnwG
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact rsA_mapped h m1
    | 2, hb => cases hb; exact rsA_mapped h m2
    | 3, hb => cases hb; exact rsA_mapped h m3
    | 4, hb => cases hb; exact (hgs.1 _ hmal).1.1
  · have hro' : r ∉ [2, 3, 4] := hro
    rw [entry_regions] at hb hb'
    have f1 := hF _ m1
    have f2 := hF _ m2
    have f3 := hF _ m3
    unfold Apart at hFG hgR a12 a13 f1 f2 f3
    dsimp only at a12 a13 f1 f2 f3
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'

/-- **At the entry**, no block allocated. -/
theorem entry_at (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) :
    At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) entry
      (Allocd rt σ0 m0 (formBlocks tc) [] []) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hrt0 := pre_rt h
  have m1 : (reg m0 .rdi, 24) ∈ rsA m0 := by simp [rsA]
  have m2 : (reg m0 .rsi, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .rdx, 24) ∈ rsA m0 := by simp [rsA]
  refine At2.entry2b (entry_wf h hC) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_)
    (align_ok hC h.2.2.1 (by decide) (fun o ho => by simp only [List.mem_singleton] at ho; subst ho; decide)
      (by rw [Cut.regions_get]; show some (g0 m0 17, 152) = _; rw [g0, entryG_low (by decide)]; rfl))
    ⟨h.2.1, fun _ _ => rfl, nofun, σ0,
      rtOk_entry hrt0, rfl, fun _ hb => by cases hb⟩
  · simp only [labW, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    subst hw
    simp only at hi ⊢
    have hb4 : ((Cut2.entry 144 [(5, 24), (4, 24), (3, 24)] labs labW 28 [2, 3, 4] copyAligned).envAt k
        (entryG m0 144 labs) m0).base (1 + 3 + 0) = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
    rw [hb4, Nat.zero_add]
    exact GotSlots.byte hrt0.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (rsA_mine h hC m1 hi).2.not_out hC
    | 2, hr => cases hr; exact (rsA_mine h hC m2 hi).2.not_out hC
    | 3, hr => cases hr; exact (rsA_mine h hC m3 hi).2.not_out hC
    | 4, hr => cases hr; exact (got_mine h hi).not_out hC

/-- The suffix's `24·n` bytes do not wrap. -/
theorem suf_lt (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) : 24 * suf.length < 2 ^ 64 := by
  have := ((pre_rs h).1 (s, 24 * suf.length) (by simp [rsP])).1
  unfold NoWrap at this
  have := s.isLt
  omega

/-- A word of a region the entry reads (the closure, RSI, or the counter, RDX). -/
theorem entry_load (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) {r : Nat}
    {a : BitVec 64} (hr : (entry.envAt k (g0 m0) m0).regions[r]? = some (a, 24)) (ha : (a, 24) ∈ rsA m0)
    {o : Nat} (ho : o + 8 ≤ 24) : (entry.envAt k (g0 m0) m0).load r o 8 = word m0.dmem (off a o) := by
  have hb := Env.base_eq hr
  rw [load_word (by rw [hb]; exact (rsA_mapped h ha).shift ho), hb]
  rfl

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- **From the entry to `chk`**: the counter copied to the frame, the slices' table; the closure's and the
counter's words in the ghosts 21 to 26 (`fix`); `n + 3` past `isize::MAX / 24` ends at `handle_error`. -/
theorem entry_step (hp : Placed code k) (hSr : 144 ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ suf.length + 3 ≤ 384307168202282325 ∧
      ∃ g, At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) chk
        (Allocd rt σ0 m0 (formBlocks tc) [] (fix m0 p s suf.length)) g st (rtRel (TRel σ0 tc)))
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h hSr
  have hA := (entry_at (k := k) h hC).toRel (rel := rtRel (TRel σ0 tc))
  have hstd := std_cut h hC hA (by decide +kernel)
  have hn := suf_lt h
  have m2 : (reg m0 .rsi, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .rdx, 24) ∈ rsA m0 := by simp [rsA]
  have hb2 : (entry.envAt k (g0 m0) m0).regions[2]? = some (reg m0 .rsi, 24) := by rw [entry_regions]; rfl
  have hb3 : (entry.envAt k (g0 m0) m0).regions[3]? = some (reg m0 .rdx, 24) := by rw [entry_regions]; rfl
  have hrsi0 : off (reg m0 .rsi) 0 = reg m0 .rsi := BitVec.add_zero _
  -- the closure's words
  have hw0 : (entry.envAt k (g0 m0) m0).load 2 0 8 = p := by
    rw [entry_load h hb2 m2 (by omega), hrsi0, word_of_usizeAt h.2.2.2.2.2.1, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hw8 : (entry.envAt k (g0 m0) m0).load 2 8 8 = s := by
    rw [entry_load h hb2 m2 (by omega), word_of_usizeAt h.2.2.2.2.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw16 : (entry.envAt k (g0 m0) m0).load 2 16 8 = BitVec.ofNat 64 suf.length := by
    rw [entry_load h hb2 m2 (by omega), word_of_usizeAt h.2.2.2.2.2.2.2.1]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨_, _, hpc⟩ => ?_, trivial⟩
  · -- `n + 3` within bounds: `chk`
    have hcap : suf.length + 3 ≤ 384307168202282325 := by
      have hle := (ule_test _ _ hc.1).mp rfl
      have e : ((Sym.bin .add .W64 (.lit 3) (.load 2 16 8)).eval (entry.envAt k (g0 m0) m0)).toNat =
          suf.length + 3 := by
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        rw [hw16]
        have := cap_toNat (BitVec.ofNat 64 suf.length)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hn)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := suf.length) (by omega)] at this
        exact this
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num)] at hle
      exact hle
    have hfx : ∀ q ∈ fix m0 p s suf.length, gOf loads (entry.envAt k (g0 m0) m0) q.1 = q.2 := by
      intro q hq
      simp only [fix, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw0
      · exact hw8
      · exact hw16
      · exact entry_load h hb3 m3 (by omega)
      · exact entry_load h hb3 m3 (by omega)
      · exact entry_load h hb3 m3 (by omega)
    have hB := allocd_next (B := chk) hC hA hstd (by decide +kernel) (by decide) hm hpc (σs := loads) (p := 5)
      (lim := [(0, 0, 144)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl
      (fun q hq => by cases hq) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨hcap, _, { hB with p := ⟨hB.p.1, hB.p.2.1, hfx, hB.p.2.2.2⟩ }⟩)
  · -- `n + 3` too large: `handle_error`
    exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

sym_walk wChk := run code (jumpTable code) cuts chk.i chk.S

/-- **From `chk` to `post`**: `malloc(24·(n+3))` for the result's buffer (a size of zero is not one). -/
theorem chk_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 144 ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hcap : suf.length + 3 ≤ 384307168202282325)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) chk
      (Allocd rt σ0 m0 (formBlocks tc) [] (fix m0 p s suf.length)) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) post
      (AllocdPost rt σ0 m0 (formBlocks tc) [] (fix m0 p s suf.length) 27 (24 * (suf.length + 3))) g' st'
          (rtRel (TRel σ0 tc))) st := by
  have hstd := std_cut h hC hA (by decide +kernel)
  have hn := suf_lt h
  have h23 : g 23 = BitVec.ofNat 64 suf.length := hA.p.2.2.1 (23, BitVec.ofNat 64 suf.length) (by simp [fix])
  have hn' : (g 23).toNat = suf.length := by rw [h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsize : (sizeG.eval (chk.envAt k g st.data)).toNat = 24 * (suf.length + 3) := by
    rw [sizeG_eval, show (chk.envAt k g st.data).vars 23 = g 23 from rfl, size_toNat _ (by omega), hn']
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wChk ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- a size of zero: none
    exfalso
    have h0 := (zero_test sizeG hc.1).mp rfl
    rw [h0] at hsize
    simp at hsize
  · -- `malloc`
    have hdi : (reg st1.data .rdi).toNat = 24 * (suf.length + 3) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi sizeG rfl]
      exact hsize
    exact Eventually.mono (malloc_call_of_rt (fun _ => trel_own) (fun _ => trel_out) (fun _ => trel_live h)
        (B := post) hC (by omega) hmal hA hstd (by decide +kernel) (by decide) hm
      hpc rfl rfl hdi (σs := []) (j := 27) (p := 5) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix_gC (by rw [fix_ids]; decide) hA.p.2.2.1) (by omega))
      fun st2 h => ⟨_, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
