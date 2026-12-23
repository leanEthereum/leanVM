module

public import ProverAsm.Layout.TableFill.Tls
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# `memcpy` within the frame

`DEREF`, `JUMP`, `Arith` and `KECCAK` build the padding block in their frame and then `memcpy` it to the closure's
buffer, also in the frame. `frame_memcpy`: from a cut with the head's regions, a walk's leaf at the call of `memcpy`
(RDI and RSI region `0`'s offsets `dO` and `sO`, RDX `n`, RSP the frame's base) reaches the cut `B` after it, under
`memcpy`'s contract; the frame's bytes at `dO` are then those at `sO` (`FrameCopied`). `At2.copied` gives `B` the
words of the source's block at the destination (`copyW`), which a cut cannot inherit through the call, and drops
the words it no longer needs.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64 (InRange.exists inRange_add)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Witness.X64.Tramp (Copied)

@[expose] public section

/-- Region `0`'s words of `ws` in `[sO, sO + n)`, moved to `dO`. -/
def copyW (sO dO n : Nat) (ws : List Write) : List Write :=
  (ws.filter fun w => w.r == 0 && decide (sO ≤ w.off) && decide (w.off + w.n ≤ sO + n)).map
    fun w => { w with off := w.off - sO + dO }

section
variable [Kraken.Labels]

/-- The frame's `n` bytes at `dO` are those at `sO`. -/
def FrameCopied (O : Offs) (c : Call) (dO sO n : Nat) (d : MachineData) : Prop :=
  ∀ j < n, d.dmem.get? (fb O c + BitVec.ofNat 64 (dO + j)) = d.dmem.get? (fb O c + BitVec.ofNat 64 (sO + j))

end

section
variable [Host] {k : Nat} {O : Offs} {c : Call}

/-- **The copied block's words**: at a cut whose region `0` is the frame, the frame's bytes at `dO` those at `sO`, the
cut holds the source's words at the destination too, and of its own words those `keep` keeps. -/
theorem At2.copied {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H B P g st) {dO sO n : Nat} (hb0 : (B.envAt k g st.data).base 0 = fb O c)
    (hcp : FrameCopied O c dO sO n st.data) (keep : Write → Bool) :
    At2 k m0 fsz Out H { B with words := B.words.filter keep ++ copyW sO dO n B.words } P g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with known := fun w hw i hi => ?_ }, hA.kept, hA.frame, hA.outer, hA.born,
    hA.p⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact hA.m.known w (List.mem_filter.mp hw).1 i hi
  · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw0
    obtain ⟨hw0, ⟨hr, hlo⟩, hhi⟩ := hw0
    change i < w0.n at hi
    have h := hA.m.known w0 hw0 i hi
    show (B.envAt k g st.data).mem0.get? ((B.envAt k g st.data).base w0.r + _) = _
    rw [hr, hb0] at h ⊢
    have e := hcp (w0.off - sO + i) (by omega)
    rw [show dO + (w0.off - sO + i) = w0.off - sO + dO + i by omega,
      show sO + (w0.off - sO + i) = w0.off + i by omega] at e
    exact e.trans h

variable (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **A call of `memcpy` within the frame**: from a cut `A` with the head's regions, memory since the entry `MemAt`,
a walk's leaf at the call (RDI region `0`'s `dO`, at least `8`, RSI its `sO`, RDX `n`, the two ranges in the frame and
apart, RSP the frame's base) whose writes are in the frame and `filled` reaches the cut `B` after it, under `memcpy`'s
contract with `Sr` bytes of stack. The facts `P'` from the call's return, where the frame's bytes at `dO` are those at
`sO` and the frame's other bytes those at the call. -/
theorem frame_memcpy_kept (hO : OffsOk O c) {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hspec : MemcpySpec Sr) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hsh : HeadShape O A) (hBsh : HeadShape O B)
    (hBb : B.bounds = []) (hmem : MemAt c st.data) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i)) {dO sO n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 dO)) (hrsi : S.reg .rsi = some (.ptr 0 sO))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (h8 : 8 ≤ dO) (hn : 0 < n)
    (hd : dO + n ≤ O.fsz) (hs : sO + n ≤ O.fsz) (hap : dO + n ≤ sO ∨ sO + n ≤ dO) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 26 ≤ q.1) {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hok : callOk2 σ [] [] A B 11 S lim [(0, dO, dO + n)] [] = true)
    (hcov : (A.dirty ++ lim ++ [(0, dO, dO + n)]).all (covered σ [] A B) = true)
    (hP : ∀ st2 : MachineState, MemAt c st2.data → FrameCopied O c dO sO n st2.data →
      (∀ o, o < O.fsz → (o < dO ∨ dO + n ≤ o) →
        st2.data.dmem.get? (fb O c + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb O c + BitVec.ofNat 64 o)) →
      P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P'
      (gOf σ (A.envAt k g st.data)) st2) st1 := by
  let env := A.envAt k g st.data
  have hfb := fb_toNat he hS (O := O)
  have h0 := he.rtPre.1.1
  have hnw := frame_nw he hS (O := O)
  unfold NoWrap at hnw
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hww : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have hmem1 : MemAt c st1.data := by
    refine ⟨hm.df.trans hmem.1, hk1, fun p h1 h2 => (hso p fun h => ?_).trans (hmem.2.2 p h1 h2)⟩
    rcases lim_ws he hS hA hsh.rs hsh.al hlim h with h | h
    · exact h1 h
    · exact h2 h
  have hb0 : env.base 0 = fb O c := by
    rw [rsH_base hsh.rs g st.data (r := 0) (j := 17) (n := O.fsz + 8) rfl]
    exact eq_sub_of_add_eq hA.fixed.base
  have hr0 : env.regions[0]? = some (fb O c, O.fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hsh.rs]
    simp only [rsH, List.getElem?_cons_zero, Option.map_some]
    rw [eq_sub_of_add_eq hA.fixed.base]
  have hptr : ∀ {r : Reg64} {o : Nat}, S.reg r = some (.ptr 0 o) → reg st1.data r = fb O c + BitVec.ofNat 64 o :=
    fun {r o} h => by
      rw [show reg st1.data r = _ from hm.regs _ _ h]
      show env.base 0 + BitVec.ofInt 64 (o : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
  have hrsp1 : rspOf st1.data = fb O c := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr hrsp, BitVec.add_zero]
  have hdst := hptr hrdi
  have hsrc := hptr hrsi
  have hn64 : n < 2 ^ 64 := by omega
  have hcnt : (reg st1.data .rdx).toNat = n := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hfo : ∀ o, o < O.fsz + 8 → (fb O c + BitVec.ofNat 64 o).toNat = (fb O c).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hfm := frame_mapped he hS (O := O)
  have hmap : ∀ o, o + n ≤ O.fsz → Mapped st1.data.dmem (fb O c + BitVec.ofNat 64 o) n := fun o ho i hi => by
    rw [addr_add]; exact hk1 _ (hfm (o + i) (by omega))
  have hrt := rtPre_callee he hS hSr hrsp1 hk1 hmem1.2.2
  have hpre : MemcpyPre st1.data := by
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hrt.1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdst, hcnt]; exact hmap dO hd
    · rw [hsrc, hcnt]; exact hmap sO hs
    · rw [hdst, hcnt]; unfold NoWrap; rw [hfo dO (by omega)]; omega
    · rw [hsrc, hcnt]; unfold NoWrap; rw [hfo sO (by omega)]; omega
    · rw [hdst, hsrc, hcnt]; unfold Apart; rw [hfo dO (by omega), hfo sO (by omega)]; omega
    · rw [hdst, hcnt, hrsp1]; unfold Apart; rw [hfo dO (by omega)]; omega
  -- the callee's scratch lies below the frame
  have hscr_lt : ∀ a, scratch st1.data Sr a → a.toNat < (fb O c).toNat := fun a h => by
    unfold scratch at h
    rw [hrsp1, inRange_iff (by rw [rsp_sub (by omega), hfb]; omega), rsp_sub (by omega), hfb] at h
    omega
  have hscr : ∀ a, scratch st1.data Sr a → Out O c a := fun a h => by
    refine .inr ?_
    unfold scratch at h
    rw [hrsp1] at h
    have e1 : (fb O c - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - O.fsz - Sr := by
      rw [rsp_sub (by omega), hfb]
    exact ProverAsm.Commit.X64.inRange_sub h (by rw [e1, rsp_sub h0]; omega) (by rw [e1, rsp_sub h0]; omega)
  have hsc : ∀ j < (reg st1.data .rdx).toNat, ¬ scratch st1.data Sr (reg st1.data .rdi + BitVec.ofNat 64 j) :=
    fun j hj h => by
      rw [hcnt] at hj
      have := hscr_lt _ h
      rw [hdst, addr_add, hfo _ (by omega)] at this
      omega
  have hsrcM : Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat := by
    rw [hsrc, hcnt]; exact hmap sO hs
  refine At2.call (B := B) (σ := σ) (res := []) (resM := []) (p := 11) (lim := lim) (clim := [(0, dO, dO + n)])
    (cp := []) (Rc := scratch st1.data Sr) (H' := fun _ _ => False) (P' := P') hA hm hpc hspec
    ⟨hpre, hrt.1, hmem1.1⟩ rfl hok fun st2 ⟨hup, hdf2⟩ => ?_
  obtain ⟨hc, hso2, hk2, hsv⟩ := Copied.of_memcpy hup hsrcM hsc
  rw [hdst, hsrc, hcnt] at hc
  rw [hdst, hcnt] at hso2
  -- a byte in the destination is in the callee's range
  have hdW : ∀ a, InRange (fb O c + BitVec.ofNat 64 dO) n a → InLim env [(0, dO, dO + n)] a := fun a h => by
    rw [inRange_iff (by rw [hfo dO (by omega)]; omega), hfo dO (by omega)] at h
    exact ⟨_, List.mem_singleton_self _, fb O c, O.fsz + 8, hr0, by simp only; omega, by simp only; omega⟩
  have happ : ∀ (r : Nat) (b : BitVec 64) (n' : Nat), env.regions[r]? = some (b, n') →
      ∀ i < n', ¬ scratch st1.data Sr (b + BitVec.ofNat 64 i) := by
    intro r b n' hr i hi h
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · have hb : env.base 0 = b := Env.base_eq hr
      have hrr : (A.regions g)[0]? = some (b, n') := hr
      rw [Cut.regions_get, hsh.rs] at hrr
      simp only [rsH, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrr
      obtain ⟨-, rfl⟩ := hrr
      rw [hb0] at hb
      subst hb
      have := hscr_lt _ h
      rw [hfo i (by omega)] at this
      omega
    · exact (rsH_off he hS hO hA hsh st.data hr1 hr i hi).2 (scratchRet_callee he hS hSr hrsp1 (by
        unfold scratch at h; unfold scratchRet; exact ProverAsm.Commit.X64.inRange_sub h (le_refl _) (by omega)))
  have heff : CallEff env (Out O c) c.m0 B (gC σ [] [] env st2.data) 11 [(0, dO, dO + n)] (scratch st1.data Sr)
      st1.data st2.data :=
    ⟨hso2.mono fun a h => h.elim (fun h => .inl (hdW a h)) (fun h => .inr (.inl h)),
      fun a h => .inl (hscr a h), happ, hk2, fun r hr => hsv r hr⟩
  let envB := B.envAt k (gC σ [] [] env st2.data) st2.data
  have hg : ∀ j, j < 26 → gC σ [] [] env st2.data j = g j := fun j hj => by
    rw [gC_gok σ [] [] env st2.data j (by simp [exOf]), sv, lookup_none fun q hq e => by
      have := hσ q hq; omega]
    rfl
  have hbB : ∀ r j n', (rsH O)[r]? = some (j, n') → j < 26 → envB.base r = env.base r := fun r j n' h hj =>
    (rsH_base hBsh.rs _ st2.data h).trans ((hg j hj).trans (rsH_base hsh.rs g st.data h).symm)
  have hb1 : env.base 1 = c.ctx := by
    rw [rsH_base hsh.rs g st.data (r := 1) (j := 4) (n := 96) rfl]
    exact hA.fixed.regs .rsi
  -- the memory since the entry, the copy
  have hframe : ∀ a, InRange (fb O c + BitVec.ofNat 64 dO) n a → scratchRet c.m0 c.S a := fun a h => by
    rw [inRange_iff (by rw [hfo dO (by omega)]; omega), hfo dO (by omega)] at h
    exact frame_ret he hS ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hmem2 : MemAt c st2.data := by
    refine ⟨hdf2, hk1.trans hk2, fun p h1 h2 => (hso2 p fun h => ?_).trans (hmem1.2.2 p h1 h2)⟩
    rcases h with h | h
    · exact h1 (hframe p h)
    · exact h1 (scratchRet_callee he hS hSr hrsp1 (by
        unfold scratch at h; unfold scratchRet; exact ProverAsm.Commit.X64.inRange_sub h (le_refl _) (by omega)))
  have hcopy : FrameCopied O c dO sO n st2.data := fun j hj => by
    rw [← addr_add, hc j hj, addr_add]
    refine (hso2 _ fun h => ?_).symm
    rcases h with h | h
    · rw [inRange_iff (by rw [hfo dO (by omega)]; omega), hfo dO (by omega), hfo (sO + j) (by omega)] at h
      omega
    · have := hscr_lt _ h
      rw [hfo (sO + j) (by omega)] at this
      omega
  have hkeep : ∀ o, o < O.fsz → (o < dO ∨ dO + n ≤ o) →
      st2.data.dmem.get? (fb O c + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb O c + BitVec.ofNat 64 o) :=
    fun o ho hout => hso2 _ fun h => by
      rcases h with h | h
      · rw [inRange_iff (by rw [hfo dO (by omega)]; omega), hfo dO (by omega), hfo o (by omega)] at h
        omega
      · have := hscr_lt _ h
        rw [hfo o (by omega)] at this
        omega
  refine ⟨heff, fun q hq => absurd hq List.not_mem_nil, fresh2_none (by rw [hBsh.rs]; rfl), ?_, ?_, ?_,
    hP st2 hmem2 hcopy hkeep⟩
  · rw [hBsh.al]
    refine alias_carry (hbB 1 4 96 rfl (by decide)) (hbB 8 23 8 rfl (by decide)) (hbB 9 24 _ rfl (by decide))
      (hbB 10 25 8 rfl (by decide)) (fun o ho => load_congr (hbB 1 4 96 rfl (by decide)) fun i hi => ?_)
      (aliasH_of_match hA.m (by rw [show A.S.aliases = A.aliases from rfl, hsh.al]))
    show st2.data.dmem.get? _ = st.data.dmem.get? _
    rw [hb1]
    have hrd := he.ctxReads (o + i) (by omega)
    have hoff := off_reads he hrd
    refine (heff.frame _ fun h => ?_).trans (hso _ fun h => ?_)
    · rcases h with h | h | h
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
        rw [List.mem_singleton] at hq
        subst hq
        simp only at hb h1 h2
        rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact hoff.2 (frame_ret he hS (by unfold off; exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
      · exact hoff.2 (scratchRet_callee he hS hSr hrsp1 (by
          unfold scratch at h; unfold scratchRet; exact ProverAsm.Commit.X64.inRange_sub h (le_refl _) (by omega)))
      · obtain ⟨r, b, n', hr, hb, h1, h2⟩ := h
        rw [Cut.regions_get, hBsh.rs, List.getElem?_eq_none (by simp [rsH]; omega)] at hb
        cases hb
    · rcases lim_ws he hS hA hsh.rs hsh.al hlim h with h | h
      · exact hoff.2 h
      · exact (he.readsOff _ hrd).2.2.1 h
  · exact fun q hq => by rw [hBb] at hq; cases hq
  · intro a ha
    refine .inl ?_
    rcases ha with ha | ha
    · exact covered_all (gC_gok σ [] [] env st2.data) hcov ha
    · exact ha.elim

/-- **A call of `memcpy` within the frame**, `frame_memcpy_kept` without the frame's other bytes. -/
theorem frame_memcpy (hO : OffsOk O c) {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hspec : MemcpySpec Sr) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hsh : HeadShape O A) (hBsh : HeadShape O B)
    (hBb : B.bounds = []) (hmem : MemAt c st.data) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i)) {dO sO n : Nat}
    (hrdi : S.reg .rdi = some (.ptr 0 dO)) (hrsi : S.reg .rsi = some (.ptr 0 sO))
    (hrdx : S.reg .rdx = some (.lit n)) (hrsp : S.reg .rsp = some (.ptr 0 0)) (h8 : 8 ≤ dO) (hn : 0 < n)
    (hd : dO + n ≤ O.fsz) (hs : sO + n ≤ O.fsz) (hap : dO + n ≤ sO ∨ sO + n ≤ dO) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 26 ≤ q.1) {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hok : callOk2 σ [] [] A B 11 S lim [(0, dO, dO + n)] [] = true)
    (hcov : (A.dirty ++ lim ++ [(0, dO, dO + n)]).all (covered σ [] A B) = true)
    (hP : ∀ st2 : MachineState, MemAt c st2.data → FrameCopied O c dO sO n st2.data →
      P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P'
      (gOf σ (A.envAt k g st.data)) st2) st1 :=
  frame_memcpy_kept he hS hO hSr hspec hA hsh hBsh hBb hmem hm hpc hrdi hrsi hrdx hrsp h8 hn hd hs hap hσ hlim hok hcov
    fun st2 h1 h2 _ => hP st2 h1 h2

end

end

end ProverAsm.Layout.TableFill
