module

public import ProverAsm.Bus.X64.LayoutTables.Concat.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Concat.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat

/-!
# `concat`: the buffer

The entry cut from `ConcatFormsPre` (`entry_at`); the total `a.len + b.len` read into ghost 21, past
`isize::MAX / 24` (`384307168202282326` and above) ending at `capacity_overflow` (`entry_step`); a total of `0` takes
the dangling buffer `8`,
anything else `malloc(24 · total)` (`tot_step`), a null block ending at `handle_error` (`post_step`). At `vec`
the buffer's capacity and pointer are ghosts 21 and 22, its block the call's one new live block (`PV`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Concat

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.LayoutFormConcat

set_option Elab.async false

@[expose] public section

/-- Ghost 21 is the total. -/
def fixT (n : Nat) : List (Nat × BitVec 64) := [(21, BitVec.ofNat 64 n)]

/-- The buffer at `vec`: capacity ghost 21, pointer ghost 22. -/
def bufOf (g : Nat → BitVec 64) : Buf := ⟨(g 21).toNat, g 22⟩

section
variable [Kraken.Labels]

/-- **At `vec`**, the total `n`: the buffer's capacity `n`, its pointer nonzero and 8-byte aligned, its block the
call's one new live block. -/
def PV (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (g 21).toNat = n ∧ g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧
    σ.live = (bufOf g).block 24 ++ σ0.live ∧ ∀ x ∈ (bufOf g).block 24, NewBlk σ0 m0 σ d x.1 x.2

end

/-- `x < v` unsigned, the branch's test. -/
theorem ult_test [Kraken.Labels] {env : Env} (x : Sym) (v : Nat) {b : Bool}
    (h : (SBool.cmp .ult .W64 x (.lit v)).eval env = b) :
    b = true ↔ (x.eval env).toNat < (BitVec.ofNat 64 v).toNat := by
  rw [← h]
  show CmpOp.apply .ult .W64 (x.eval env) (BitVec.ofNat 64 v) = true ↔ _
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, decide_eq_true_eq]

/-- The bytes asked, `3 · (8 x)`: `24 x`. -/
theorem size_eq (x : BitVec 64) (hx : 24 * x.toNat < 2 ^ 64) :
    x * 8#64 + x * 8#64 * 2#64 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (x * 8#64).toNat = x.toNat * 8 := by
    rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : (x * 8#64 * 2#64).toNat = x.toNat * 16 := by
    rw [BitVec.toNat_mul, h1, show (2#64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S H Sr : Nat} {σ0 : RtState} {fa fb : List FormRs}
  {sa sb : FormsShape} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 (gotLabs ["malloc"])

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 24), (reg m0 .rsi, 48), (gotAddr "malloc", 8)] := by
  show [(g0 m0 17, 72), (g0 m0 5, 24), (g0 m0 4, 48), (g0 m0 18, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rsi
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h5, h4, h18]

/-- **The entry's environment is well formed**; the vectors and the GOT slot read-only. -/
theorem entry_wf (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hgs := hpre.1.2.2.2.2.1
  have hgo := hpre.1.2.2.2.2.2
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hmal).2.1
  have hapG : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hmal i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have m1 : (reg m0 .rdi, 24) ∈ objs sa sb m0 := by simp [objs]
  have m2 : (reg m0 .rsi, 48) ∈ objs sa sb m0 := by simp [objs]
  have o1 := objs_offStack hpre m1
  have o2 := objs_offStack hpre m2
  have a12 : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 48 :=
    (List.pairwise_cons.mp (List.pairwise_append.mp (objs_pairwise hpre)).1).1 (reg m0 .rsi, 48) (by simp)
  have hgR : Apart (gotAddr "malloc") 8 (reg m0 .rdi) 24 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got hpre.2.2.2.2.2.2.2.2.2.2.1 (by norm_num) hj hmal hi he.symm
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 64) 72 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 64) 72 := fun i hi =>
    (frame_ok hC (frame_in hC (j := i) (by omega)).1 (frame_in hC (by omega)).2).1
  have f1 := apart_frame hC o1.2
  have f2 := apart_frame hC o2.2
  have fG := apart_frame hC hapG
  have hmap2 : Mapped m0.dmem (reg m0 .rsi) 48 := fun i hi => (objs_mine hpre hS m2 hi).1
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact o1.1
    | 2, hb => cases hb; exact o2.1
    | 3, hb => cases hb; exact hnwG
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hpre.2.2.2.2.2.2.2.2.2.1
    | 2, hb => cases hb; exact hmap2
    | 3, hb => cases hb; exact (hgs.1 _ hmal).1.1
  · have hro' : r ∉ [2, 3] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at f1 f2 fG hgR a12
    dsimp only at f1 f2 fG hgR a12
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'

/-- **At the entry**, no block allocated. -/
theorem entry_at (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) entry (Allocd rt σ0 m0 [] [] []) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  have hrt0 := hpre.1
  have m1 : (reg m0 .rdi, 24) ∈ objs sa sb m0 := by simp [objs]
  have m2 : (reg m0 .rsi, 48) ∈ objs sa sb m0 := by simp [objs]
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_)
    ⟨hpre.2.1, fun _ _ => rfl, nofun, σ0,
      ⟨⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h, HoleKept.refl m0, rfl, rfl⟩, rfl,
          fun _ hb => by cases hb⟩
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    have hb3 : ((Cut2.entry 64 [(5, 24), (4, 48)] (gotLabs ["malloc"]) (gotWords 2 ["malloc"]) 12 [2, 3]).envAt k
        (entryG m0 64 (gotLabs ["malloc"])) m0).base (1 + 2 + 0) = gotAddr "malloc" :=
      entry_label_base (j := 0) (by decide)
    rw [hb3, Nat.zero_add]
    exact GotSlots.byte hrt0.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (objs_mine hpre hS m1 hi).not_out hC
    | 2, hr => cases hr; exact (objs_mine hpre hS m2 hi).not_out hC
    | 3, hr => cases hr; exact (got_mine hpre hi).not_out hC

/-- A vector's length word at the entry. -/
theorem entry_len (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) {o : Nat} (ho : o + 8 ≤ 48) {n : Nat}
    (hu : UsizeAt m0.dmem (off (reg m0 .rsi) o) n) : (entry.envAt k (g0 m0) m0).load 2 o 8 = BitVec.ofNat 64 n := by
  have hb : (entry.envAt k (g0 m0) m0).regions[2]? = some (reg m0 .rsi, 48) := by rw [entry_regions]; rfl
  have hmap2 : Mapped m0.dmem (reg m0 .rsi) 48 := vecs_mapped hpre.2.2.2.2.1.1 hpre.2.2.2.2.2.1.1
  rw [load_word (by rw [Env.base_eq hb]; exact hmap2.shift ho), Env.base_eq hb]
  exact word_of_usizeAt hu

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- **From the entry to `tot`**: the total `a.len + b.len` in ghost 21; past `isize::MAX / 24` it ends at
`capacity_overflow`. -/
theorem entry_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ fa.length + fb.length < 384307168202282326 ∧
      ∃ g, At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) tot
        (Allocd rt σ0 m0 [] [] (fixT (fa.length + fb.length))) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  have hA := entry_at (k := k) hpre hS
  have hstd := std_cut hpre hS hA.toRel (by decide +kernel)
  have hva := hpre.2.2.2.2.1.1
  have hvb := hpre.2.2.2.2.2.1.1
  have hl16 : (entry.envAt k (g0 m0) m0).load 2 16 8 = BitVec.ofNat 64 fa.length := entry_len hpre (by omega) hva.2.2.1
  have hl40 : (entry.envAt k (g0 m0) m0).load 2 40 8 = BitVec.ofNat 64 fb.length := by
    refine entry_len hpre (by omega) ?_
    simpa [off, addr_add] using hvb.2.2.1
  have hsum : (Sym.bin .add .W64 (.load 2 16 8) (.load 2 40 8)).eval (entry.envAt k (g0 m0) m0) =
      BitVec.ofNat 64 (fa.length + fb.length) := by
    simp only [Sym.eval, BinOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, BitVec.setWidth_eq]
    rw [hl16, hl40, BitVec.ofNat_add]
  have hlt : fa.length + fb.length < 2 ^ 64 := by
    have := hva.2.2.2.2.1
    have := hvb.2.2.2.2.1
    have := hva.2.2.2.1
    have := hvb.2.2.2.1
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨_, _, hpc⟩ => ?_, trivial⟩
  · have hb : fa.length + fb.length < 384307168202282326 := by
      have := (ult_test _ _ hc.1).mp rfl
      rw [hsum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num)] at this
      exact this
    have hB := allocd_next (B := tot) hC (hA.toRel (rel := rtRel σ0.own)) hstd (by decide +kernel) (by decide) hm hpc
      (σs := [(21, .bin .add .W64 (.load 2 16 8) (.load 2 40 8))]) (p := 4)
      (lim := [(0, 0, 64)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl
      (fun q hq => by cases hq) (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨hb, _, { hB with p := ⟨hB.p.1, hB.p.2.1, fun q hq => by
      simp only [fixT, List.mem_singleton] at hq
      subst hq
      exact hsum, hB.p.2.2.2⟩ }⟩)
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

/-- The bytes `tot` asks of `malloc`, `24 · total`, in R15 and RDI. -/
def sizeS : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))

theorem sizeS_eval {env : Env} {n : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 n) (hn : n < 384307168202282326) :
    sizeS.eval env = BitVec.ofNat 64 (24 * n) := by
  have hlt : n < 2 ^ 64 := by omega
  have e : (env.vars 21).toNat = n := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 21) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, BitVec.setWidth_eq]
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 2 = 2#64 from rfl, size_eq _ (by omega), e]

omit [Host] in
/-- The blocks of `bufOf`, a nonzero capacity: one. -/
theorem bufOf_block {g : Nat → BitVec 64} {n : Nat} (h21 : (g 21).toNat = n) (hn : n ≠ 0) :
    (bufOf g).block 24 = [(g 22, 24 * n)] := by
  simp only [Buf.block, bufOf, h21, hn, ↓reduceIte]

sym_walk wTot := run code (jumpTable code) cuts tot.i tot.S

/-- **From `tot`**: a total of `0` goes to `vec` with the dangling buffer `8`; anything else calls
`malloc(24 · total)`, which returns to `post`. -/
theorem tot_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hb : fa.length + fb.length < 384307168202282326)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) tot (Allocd rt σ0 m0 [] [] (fixT (fa.length + fb.length))) g st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) vec (PV rt σ0 m0 (fa.length + fb.length)) g' st' (rtRel σ0.own) ∨
      0 < fa.length + fb.length ∧ At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post
        (AllocdPost rt σ0 m0 [] [] (fixT (fa.length + fb.length)) 22 (24 * (fa.length + fb.length))) g' st'
            (rtRel σ0.own)) st := by
  have hS : 64 ≤ S := by omega
  have hC := ctx hpre hS
  have hstd := std_cut hpre hS hA (by decide +kernel)
  have h21 : g 21 = BitVec.ofNat 64 (fa.length + fb.length) :=
      hA.p.2.2.1 (21, BitVec.ofNat 64 (fa.length + fb.length)) (List.mem_singleton_self _)
  have hsz : sizeS.eval (tot.envAt k g st.data) = BitVec.ofNat 64 (24 * (fa.length + fb.length)) :=
    sizeS_eval h21 hb
  have hsz' : (BitVec.ofNat 64 (24 * (fa.length + fb.length))).toNat = 24 * (fa.length + fb.length) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wTot ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a total of `0`: the dangling buffer
    have hz : fa.length + fb.length = 0 := by
      have h0 := (zero_test sizeS hc.1).mp rfl
      rw [hsz] at h0
      have := congrArg BitVec.toNat h0
      rw [hsz', show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    obtain ⟨hdf, -, -, σ, hrt, hl, -⟩ := hA.p
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ ⟨_, .inl (hA.next (B := vec) hm hpc (σ := [(21, .lit 0), (22, .lit 8)]) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, by rw [hz]; rfl, by show BitVec.ofNat 64 8 ≠ 0; decide,
        by show (BitVec.ofNat 64 8).toNat % 8 = 0; decide, σ,
        hrt.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ _ _ _ h => h),
        by rw [hl]; rfl, fun x hx => by cases hx⟩)⟩
  · -- `malloc(24 · total)`
    have hnz : fa.length + fb.length ≠ 0 := fun h0 => by
      have := (zero_test sizeS hc.1).mpr (by rw [hsz, h0]; rfl)
      cases this
    have hdi : (reg st1.data .rdi).toNat = 24 * (fa.length + fb.length) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi sizeS rfl, hsz, hsz']
    exact Eventually.mono (malloc_call_of_rt (fun _ h => h) (fun _ h => .inl (.inl h)) (fun _ h => .inl h)
      (B := post) hC hSr hmal hA hstd (by decide +kernel) (by decide) hm
      hpc rfl rfl hdi (σs := []) (j := 22) (p := 4) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) (by decide)
      (fix_gC (by rw [show (fixT (fa.length + fb.length)).map (·.1) = [21] from rfl]; decide) hA.p.2.2.1)
      (by omega))
      fun st2 h => ⟨_, .inr ⟨by omega, h⟩⟩

sym_walk wPost := run code (jumpTable code) cuts post.i post.S

/-- **After `malloc`**: a null block ends at `handle_error`; a block is the buffer. -/
theorem post_step (hp : Placed code k) (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0)
    (hn0 : 0 < fa.length + fb.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) post
      (AllocdPost rt σ0 m0 [] [] (fixT (fa.length + fb.length)) 22 (24 * (fa.length + fb.length))) g st
          (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) vec (PV rt σ0 m0 (fa.length + fb.length)) g' st'
          (rtRel σ0.own)) st := by
  have h21 : g 21 = BitVec.ofNat 64 (fa.length + fb.length) :=
      hA.p.2.2.1 (21, BitVec.ofNat 64 (fa.length + fb.length)) (List.mem_singleton_self _)
  have hb : fa.length + fb.length < 2 ^ 64 := by
    have := hpre.2.2.2.2.1.1.2.2.2.2.1
    have := hpre.2.2.2.2.2.1.1.2.2.2.2.1
    have := hpre.2.2.2.2.1.1.2.2.2.1
    have := hpre.2.2.2.2.2.1.1.2.2.2.1
    omega
  have h21' : (g 21).toNat = fa.length + fb.length := by rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨_, _, hpc⟩ => ?_, trivial⟩
  · have h0 : g 22 ≠ 0 := fun h => by
      have := (zero_test (env := post.envAt k g st.data) (.var 22) (b := false)
          (by simpa [SBool.eval] using hc.1)).mpr h
      cases this
    obtain ⟨hdf, -, -, σ, hrt, -, hcase⟩ := hA.p
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hbl := bufOf_block (g := g) h21' (by omega)
    refine .done _ (.inr ⟨_, hA.next (B := vec) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h21', h0, h8, σ,
        hrt.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
          (fun _ _ _ _ h => h),
        ?_, ?_⟩⟩)
    · show σ.live = (bufOf g).block 24 ++ σ0.live
      rw [hbl, hl]
      rfl
    · show ∀ x ∈ (bufOf g).block 24, _
      rw [hbl]
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hnb.kept hk
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

end

end

end ProverAsm.Bus.X64.LayoutTables.Concat
