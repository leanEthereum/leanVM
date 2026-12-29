module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
public import ProverAsm.Bus.X64.LayoutTables.BytesOf
import ProverAsm.Heavy

/-!
# A function's contract and its use by a function

- `CallOk rt S σ objs gv m`: what a function takes: the runtime's precondition; the ranges `objs`, the caller's, apart
  from each other; the live blocks `gv` that it may free or move;
- `CTo`: a contract in this form. Its return: `Eff`, the blocks `came` in the place of `gv`, and what they hold;
- `CallOk.pm`, `CallOk.obj`: the callee starts from it (`AtO.start`);
- `AtO.callC`: the caller uses it;
- `HeldO.image`: the loaded image's objects at a call; `usizes_word`: the words of its constants.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks SpecTo live_apart inRegions_append inRegions_perm)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What a function takes at its call.** -/
structure CallOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (objs gv : List Blk) (m : MachineData) :
    Prop where
  pre : RtPre rt S σ m
  df : m.df = false
  live : ∃ r0, σ.live.Perm (gv ++ r0)
  rgs : ∀ b ∈ objs, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → (m.dmem.get? a).isSome ∧ ¬ σ.own a ∧
    ¬ scratchRet m S a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a
  apart : objs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  off : ∀ a, InRegions gv a → ¬ scratchRet m S a ∧ ¬ InRegions objs a

/-- **A contract**: from `CallOk` for the ranges `objs m` and the blocks `gv` with `Pre`, a run to the return, where it
has written the ranges `wl m` and the blocks `came` with `Post` are in the place of `gv`; or to a stop in `Stp`. -/
def CTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (l : Label) (objs wl : MachineData → List Blk)
    (gv : List Blk) (Pre : RtState → MachineData → Prop) (Post : MachineData → List Blk → MachineData → Prop) : Prop :=
  ∀ σ, SpecTo Stp (Kraken.label! l) (fun m ↦ CallOk rt S σ (objs m) gv m ∧ Pre σ m)
    fun m m' ↦ ∃ σ2 came, Eff rt S σ σ2 (InRegions (wl m)) gv came m m' ∧ Post m came m'

end

public section

variable [Host] {rt : Runtime} {S F Sc k nb : Nat} {σ : RtState} {gv : List Blk} {m : MachineData}
  {objs : List (Reg64 × Nat)} {wl : List Blk}

/-- The callee's side. -/
theorem CallOk.pm (h : CallOk rt S σ (objAt m objs) gv m) (hF : F ≤ S) (hwl : ∀ b ∈ wl, b ∈ objAt m objs) :
    ∃ r0, (Pm.mk rt S F σ m wl gv r0).Ok := by
  obtain ⟨r0, hl⟩ := h.live
  refine ⟨r0, h.pre, hF, h.df, hl, fun a ⟨b, hb, ha⟩ ↦ ?_, fun a ha ↦ (h.off a ha).1⟩
  obtain ⟨h1, h2, h3, h4⟩ := (h.rgs b (hwl b hb)).2.2 a ha
  refine ⟨h1, ?_, h3, h4⟩
  rintro (h' | h' | h')
  · exact h2 h'
  · exact not_isNone_of_isSome h1 h'
  · exact (h.off a h').2 ⟨b, hwl b hb, ha⟩

theorem CallOk.obj (h : CallOk rt S σ (objAt m objs) gv m) {r0 : List Blk} {wr : List Nat}
    (hwr : ∀ r ∈ wr, ∃ j b, r = j + 1 ∧ (objAt m objs)[j]? = some b ∧ b ∈ wl) :
    ObjOk (Pm.mk rt S F σ m wl gv r0) objs wr := by
  refine ⟨fun b hb ↦ ⟨(h.rgs b hb).1, (h.rgs b hb).2.1, fun a ha ↦ ?_⟩, h.apart, hwr⟩
  obtain ⟨h1, h2, h3, h4⟩ := (h.rgs b hb).2.2 a ha
  refine ⟨h1, ?_, h3, h4⟩
  rintro (h' | h' | h')
  · exact h2 h'
  · exact not_isNone_of_isSome h1 h'
  · exact (h.off a h').2 ⟨b, hb, ha⟩

variable {z : Pm} {wr : List Nat} {A B : Cut2} {bl : (Nat → BitVec 64) → List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

/-- **The caller's side**, in the state `d` at the call: each range is the caller's own or in the blocks `rest`. -/
theorem HeldO.callOk {bl0 op rest : List Blk} {Q : DataMem → Prop} {d : MachineData} {ob : List Blk}
    (H : HeldO z bl0 op Q σ d) (C : z.Ok) (hsp : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S)
    (hbl : bl0.Perm (gv ++ rest)) (hob : ∀ b ∈ ob, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a →
      (z.Mine a ∨ InRegions rest a) ∧ ¬ scratchRet d Sc a)
    (hap : ob.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) : CallOk z.rt Sc σ ob gv d := by
  have hgv : ∀ {a}, InRegions gv a → InRegions bl0 a := fun h ↦
    (inRegions_perm hbl).mpr (inRegions_append.mpr (.inl h))
  have hrs : ∀ {a}, InRegions rest a → InRegions bl0 a := fun h ↦
    (inRegions_perm hbl).mpr (inRegions_append.mpr (.inr h))
  refine ⟨H.rtPre C hsp hSc, H.df, ⟨rest ++ z.r0, ?_⟩, fun b hb ↦ ?_, hap, fun a ha ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · rw [← List.append_assoc]
    exact H.live.trans (hbl.append_right _)
  · obtain ⟨h1, h2, h3⟩ := hob b hb
    refine ⟨h1, h2, fun a ha ↦ ?_⟩
    obtain ⟨h4, h5⟩ := h3 a ha
    rcases h4 with h4 | h4
    · obtain ⟨-, h6, h7, -⟩ := C.mine h4
      exact ⟨H.kept h6, fun h ↦ h6 (H.own h), h5, h7⟩
    · obtain ⟨h6, h7, h8, -⟩ := H.block_byte (hrs h4)
      exact ⟨h6, h7, h5, h8⟩
  · exact (C.stack_byte (C.callee_stack hsp hSc h)).2.1 (H.block_byte (hgv ha)).2.2.2
  · rintro ⟨b, hb, h⟩
    rcases ((hob b hb).2.2 a h).1 with h' | h'
    · exact (C.mine h').2.1 (H.block_byte (hgv ha)).2.2.2
    · exact live_apart H.apart (H.live.trans (hbl.append_right _)) ha h'

/-- A slot of the caller's frame is off the callee's stack. -/
theorem Pm.Ok.slot_off (C : z.Ok) {d : MachineData} (hsp : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) {o n : Nat}
    (ho : 8 ≤ o) (hn : o + n ≤ z.F) (h0 : 0 < n) : NoWrap (off z.base o) n ∧ ∀ a, InRange (off z.base o) n a →
      z.Mine a ∧ ¬ scratchRet d Sc a := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have he : (off z.base o).toNat = z.base.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun a ha ↦ ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he] at ha
  refine ⟨.inl ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)), fun h ↦ ?_⟩
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hsp]; omega) (by rw [hsp]; omega), hsp] at h
  omega

/-- **A call by contract.** -/
theorem AtO.callC (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop}
    {ob wo : MachineData → List Blk} {rest : List Blk} {Pre : RtState → MachineData → Prop}
    {Post : MachineData → List Blk → MachineData → Prop} (hspec : CTo Stp z.rt Sc l ob wo gv Pre Post)
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs res resM Sy lim clim = true) (hSc : Sc + z.F ≤ z.S) (hbl : (bl g).Perm (gv ++ rest))
    (hrest : ∀ a, InRegions (blks nb A g) a → InRegions rest a)
    (hob : rspOf st1.data = z.base → ∀ b ∈ ob st1.data, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a →
      (z.Mine a ∨ InRegions rest a) ∧ ¬ scratchRet st1.data Sc a)
    (hap : (ob st1.data).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (hwo : ∀ a, InRegions (wo st1.data) a → InLim (A.envAt k g st.data) clim a)
    (hPre : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → rspOf st1.data = z.base → Pre σ st1.data)
    {bl' : List Blk → (Nat → BitVec 64) → List Blk} {P' : List Blk → (Nat → BitVec 64) → DataMem → Prop}
    (hPost : ∀ σ came d2, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → Post st1.data came d2 →
      (bl' came (gC σs res resM (A.envAt k g st.data) d2)).Perm (came ++ rest) ∧
        ((∀ a, InRegions rest a → ¬ InLim (A.envAt k g st.data) clim a → d2.dmem.get? a = st1.data.dmem.get? a) →
          ∀ d' : DataMem, (∀ a, InRegions (bl' came (gC σs res resM (A.envAt k g st.data) d2)) a →
            ¬ InRegions (blks nb A g) a → d'.get? a = d2.dmem.get? a) →
              P' came (gC σs res resM (A.envAt k g st.data) d2) d')) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO z k nb wr B (bl' came) (P' came) g' st2) ∨ Stp st2) st1 := by
  refine AtO.callT C hA hm hpc hspec hok hck hSc hrest (fun σ H _ hsp ↦ ⟨H.callOk C hsp hSc hbl (hob hsp) hap,
    hPre σ H hsp⟩) fun σ d2 H hsp ⟨σ2, came, E, hq⟩ ↦ ?_
  obtain ⟨h1, h2⟩ := hPost σ came d2 H hq
  exact ⟨came, σ2, gv, came, ⟨E.frame.mono (fun a h ↦ h.imp_right (hwo a)) fun _ h ↦ h, E.saved, E.df, E.hole, E.live,
    E.new⟩, hbl, h1, h2⟩

/-- **The image's objects at a call.** Each byte of `areas'` is the caller's own or in its blocks. -/
theorem HeldO.image {I : Image} {areas areas' bl0 op : List Blk} {Q : DataMem → Prop} {d : MachineData}
    (H : HeldO z bl0 op Q σ d) (C : z.Ok) (h : ImageRead I z.σ0 z.S areas z.m0) (hsp : rspOf d = z.base)
    (hSc : Sc + z.F ≤ z.S) (hwl : ∀ a, InRegions z.wl a → InRegions areas a)
    (hgv : ∀ a, InRegions z.gv a → InRegions areas a)
    (ha : ∀ a, InRegions areas' a → z.Mine a ∨ InRegions bl0 a) : ImageRead I σ Sc areas' d := by
  have key : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → ¬ z.Src q ∧ ¬ z.Wr q ∧ ¬ scratchRet z.m0 z.S q :=
      fun r hr q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := h.off r hr q hq
    have hm : (z.m0.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact h.map r hr i hi
    refine ⟨?_, ?_, h2⟩
    · rintro (h | h | h)
      · exact h1 h
      · exact not_isNone_of_isSome hm h
      · exact h3 (hgv q h)
    · rintro (h | h)
      · exact h2 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)
      · exact h3 (hwl q h)
  have h' : ImageRead I z.σ0 Sc [] d := h.callee (fun q ⟨r, hr, hq⟩ ↦ H.same (key r hr q hq).1 (key r hr q hq).2.1)
    (fun _ h ↦ .inl h) (fun q hq ↦ C.callee_stack hsp hSc hq) fun _ h ↦
        (ProverAsm.Bus.X64.LayoutOf.Body.inRegions_nil h).elim
  refine ⟨h'.link, h'.file, h'.map, fun r hr q hq ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := key r hr q hq
  refine ⟨fun h ↦ h1 (H.own h), fun h ↦ h3 (C.callee_stack hsp hSc h), fun h ↦ (ha q h).elim (fun h ↦ ?_) fun h ↦ ?_⟩
  · exact h2 (C.mine h).2.2.2
  · exact h1 (H.block_byte h).2.2.2

/-- The image's bytes, in a state of the function. -/
theorem HeldO.file {I : Image} {areas bl0 op : List Blk} {Q : DataMem → Prop} {d : MachineData}
    (H : HeldO z bl0 op Q σ d) (h : ImageRead I z.σ0 z.S areas z.m0)
    (hwl : ∀ a, InRegions z.wl a → InRegions areas a) (hgv : ∀ a, InRegions z.gv a → InRegions areas a) :
    FileAt I d.dmem := by
  have h' : ImageRead I z.σ0 z.S [] { z.m0 with dmem := d.dmem } := h.callee (fun q ⟨r, hr, hq⟩ ↦ by
    obtain ⟨h1, h2, h3⟩ := h.off r hr q hq
    have hm : (z.m0.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact h.map r hr i hi
    refine H.same ?_ ?_
    · rintro (h | h | h)
      · exact h1 h
      · exact not_isNone_of_isSome hm h
      · exact h3 (hgv q h)
    · rintro (h | h)
      · exact h2 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)
      · exact h3 (hwl q h)) (fun _ h ↦ .inl h) (fun _ h ↦ h)
    fun _ h ↦ (ProverAsm.Bus.X64.LayoutOf.Body.inRegions_nil h).elim
  exact h'.file

omit [Host] in
/-- A register that points into a region. -/
theorem reg_ptr [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Reg64} {q : Nat}
    (o : Nat) (hr : Sy.reg r = some (.ptr q (o : Int))) {b : BitVec 64} (hb : env.base q = b) : reg d r = off b o := by
  rw [show reg d r = _ from hm.regs r _ hr]
  simp only [Sym.eval, hb, BitVec.ofInt_natCast]

omit [Host] in
/-- A word of a constant of the image. -/
theorem usizes_word {d : DataMem} :
    ∀ {ws : List Nat} {a : BitVec 64}, BytesAt d a (usizes ws) → (∀ w ∈ ws, w < 2 ^ 64) →
    ∀ i (h : i < ws.length), UsizeAt d (off a (8 * i)) ws[i]
  | w :: ws, a, h, hw, i, hi => by
    have he : usizes (w :: ws) = LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64 ++ usizes ws := by
      unfold usizes
      rw [List.flatMap_cons]
    have hl : (LeanVM.Protocol.KeccakHash.wordBytes w.toUInt64).length = 8 := by
      simp [LeanVM.Protocol.KeccakHash.wordBytes]
    rw [he] at h
    match i with
    | 0 =>
      refine ⟨hw w List.mem_cons_self, ?_⟩
      rw [show off a (8 * 0) = a from BitVec.add_zero a]
      exact ProverAsm.Bus.X64.LayoutTables.bytesAt_left h
    | i + 1 =>
      have hr : BytesAt d (off a 8) (usizes ws) := fun j hj ↦ by
        have := h (8 + j) (by rw [List.length_append, hl]; omega)
        rw [List.getElem_append_right (by rw [hl]; omega)] at this
        simp only [hl, Nat.add_sub_cancel_left] at this
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      have := usizes_word hr (fun w hw' ↦ hw w (List.mem_cons_of_mem _ hw')) i (Nat.lt_of_succ_lt_succ hi)
      rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at this

omit [Host] in
/-- Eight mapped bytes are a word. -/
theorem word_exists {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : ∃ w : BitVec 64, UsizeAt d a w.toNat := by
  have hl : wordOf d a 8 < 2 ^ 64 := wordOf_lt_pow d a 8
  refine ⟨BitVec.ofNat 64 (wordOf d a 8), ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨h, rfl⟩ hl

omit [Host] in
/-- The word that a load reads. -/
theorem usizeAt_load [Kraken.Labels] {env : Env} {r o : Nat}
    (hm : ∀ i < 8, (env.mem0.get? (off (env.base r) o + BitVec.ofNat 64 i)).isSome) :
    UsizeAt env.mem0 (off (env.base r) o) ((Sym.load r o 8).eval env).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi)
    show _ = some (Sym.byteOf (env.load r o 8) i)
    rw [byteOf_load hi (Nat.le_refl 8), BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [off] at hv ⊢
    rw [hv]
    rfl

/-- Its value, from the word in memory. -/
theorem load_of {env : Env} {r o v : Nat} {b : BitVec 64} (hb : env.base r = b) (h : UsizeAt env.mem0 (off b o) v) :
    ((Sym.load r o 8).eval env).toNat = v := by
  subst hb
  have hm : ∀ i < 8, (env.mem0.get? (off (env.base r) o + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    rfl
  have h1 := ProverAsm.Bus.X64.word_of_usizeAt (usizeAt_load hm)
  have h2 := ProverAsm.Bus.X64.word_of_usizeAt h
  rw [h1] at h2
  have := congrArg BitVec.toNat h2
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt h.1] at this

end

#guard_axioms CallOk.pm
#guard_axioms HeldO.callOk
#guard_axioms AtO.callC
#guard_axioms HeldO.image
#guard_axioms HeldO.file
#guard_axioms usizes_word
#guard_axioms load_of

end ProverAsm.Bus.X64.LayoutOf.Fn
