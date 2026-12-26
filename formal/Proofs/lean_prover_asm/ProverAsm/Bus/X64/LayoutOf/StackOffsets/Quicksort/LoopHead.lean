module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Part
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksP1

/-!
# `quicksort`'s partition loop: its head

`lp_step`: at the limit `0` to eager `drift::sort`'s call (`dc`; `dc_step`: it sorts `cur`, `d0`);
from `64` words `median3_rec` picks the pivot (`m3r`); below, `cur`'s words `0`, `4 (n / 8)`,
`7 (n / 8)` after their bounds checks (`md`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

theorem frameCut_lp : FrameCut lp := ⟨rfl, fun q hq => by simpa [lp] using hq⟩
theorem frameCut_md : FrameCut md := ⟨rfl, fun q hq => by simpa [md] using hq⟩
theorem frameCut_m3r : FrameCut m3r := ⟨rfl, fun q hq => by simpa [m3r] using hq⟩
theorem frameCut_d0 : FrameCut d0 := ⟨rfl, fun q hq => by simpa [d0] using hq⟩
theorem frameCut_dc : FrameCut dc := ⟨rfl, fun q hq => by simpa [dc] using hq⟩

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_shr3 {a : Sym} {x : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (Sym.bin .shr .W64 a (.lit 3)).eval E = BitVec.ofNat 64 (x / 8) := by
  show BinOp.apply .shr .W64 (a.eval E) (BitVec.ofNat 64 3) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 3#64).toNat &&& 63 = 3 by decide, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem ev_shl5 {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hy : 32 * y < 2 ^ 64) :
    (Sym.bin .shl .W64 a (.lit 5)).eval E = BitVec.ofNat 64 (32 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 5) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 5#64).toNat &&& 63 = 5 by decide, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  congr 1
  omega

theorem ev_mulLit {a : Sym} {y c : Nat} (ha : a.eval E = BitVec.ofNat 64 y) :
    (Sym.bin .mul .W64 a (.lit c)).eval E = BitVec.ofNat 64 (y * c) := by
  show BinOp.apply .mul .W64 (a.eval E) (BitVec.ofNat 64 c) = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [ha, ← BitVec.ofNat_mul]

/-- `cur`'s word `4 (n / 8)`, the second candidate. -/
theorem ev_vBS {v : BitVec 64} {n : Nat} (h22 : E.vars 22 = v) (h23 : E.vars 23 = BitVec.ofNat 64 n)
    (hn : 8 * n ≤ 2 ^ 64) : vBS.eval E = v + BitVec.ofNat 64 (8 * (4 * (n / 8))) := by
  rw [vBS, ev_add]
  show E.vars 22 + (Sym.bin .shl .W64 nq (.lit 5)).eval E = _
  have hq : nq.eval E = BitVec.ofNat 64 (n / 8) := ev_shr3 (a := .var 23) h23 (by omega)
  rw [h22, ev_shl5 (y := n / 8) hq (by omega)]
  congr 2
  omega

/-- `cur`'s word `7 (n / 8)`, the third candidate. -/
theorem ev_vCS {v : BitVec 64} {n : Nat} (h22 : E.vars 22 = v) (h23 : E.vars 23 = BitVec.ofNat 64 n)
    (hn : 8 * n ≤ 2 ^ 64) : vCS.eval E = v + BitVec.ofNat 64 (8 * (7 * (n / 8))) := by
  rw [vCS, ev_add]
  show E.vars 22 + (Sym.bin .mul .W64 nq (.lit 56)).eval E = _
  have hq : nq.eval E = BitVec.ofNat 64 (n / 8) := ev_shr3 (a := .var 23) h23 (by omega)
  rw [h22, ev_mulLit hq]
  congr 2
  omega

/-- The limit is `0`. -/
theorem cond_lim0 {ℓ : Nat} (h25 : E.vars 25 = BitVec.ofNat 64 ℓ) (hℓ : ℓ < 2 ^ 32) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.var 25) (.var 25)) (.lit 0)).eval E = decide (ℓ = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.vars 25) (E.vars 25)) (BitVec.ofNat 64 0) = _
  rw [h25]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self]
  by_cases h : ℓ = 0
  · subst h; decide
  · have hne : BitVec.ofNat 32 ℓ ≠ 0#32 := fun he => h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hℓ] at this)
    simp [h, hne]

/-- Below `64` words. -/
theorem cond_lt64 {n : Nat} (h23 : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.var 23) (.lit 64)).eval E = decide (n < 64) := by
  show CmpOp.apply .ult .W64 (E.vars 23) (BitVec.ofNat 64 64) = _
  rw [h23, ult_nat hn (by decide)]

end

/-! ## A call with results -/

/-- `gC` on the frame's ghost, the results' ghosts from `18` on. -/
theorem gC_low [Kraken.Labels] {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {E : Env}
    {d : MachineData} (hres : (res.map (·.2)).all (fun j => decide (18 ≤ j)) = true) {j : Nat}
    (hj : j < 18) : gC σ' res [] E d j = (sv σ' j).eval E := by
  unfold gC
  have : res.find? (fun q => q.2 == j) = none := by
    rw [List.find?_eq_none]
    intro q hq h
    have := List.all_eq_true.mp hres q.2 (List.mem_map_of_mem hq)
    simp only [decide_eq_true_eq] at this
    simp only [beq_iff_eq] at h
    omega
  rw [this]
  rfl

section
variable [Host] {rt : Runtime} {S S' L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A call leaf with results** to the cut after the call: `call_at` with the callee's results in
the ghosts `res`, so the next cut's regions and facts are the returned state's. -/
theorem call_atR (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hS' : S' + 128 ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty)
    (hbd : B.bounds = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ AtStop st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' res [] A B p Sy (writable A) clim [] = true)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → VS m0 a)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → RtPost rt S' σ σ G st1.data d2 ∧ d2.df = false)
    (hB : ∀ d2 : MachineData, Qc st1.data d2 → Keeps σ S m0 d2.dmem →
      SameOutside st1.data.dmem d2.dmem
        (fun a => σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) →
      RegsOk σ S m0 B (gC σ' res [] (A.envAt k g st.data) d2) ∧
      BornApart B (gC σ' res [] (A.envAt k g st.data) d2) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ' res [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ' res [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q' (gC σ' res [] (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ AtStop st2) st1 := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hww : writesWithin Sy (writable A) = true := hok'.1.1.1.1.2
  have hfx : σ'.all (fun q => decide (18 ≤ q.1)) = true := hok'.1.1.1.1.1.1.1.1.1.1.1
  have hres : (res.map (·.2)).all (fun j => decide (18 ≤ j)) = true := by
    have := hok'.1.1.1.1.1.1.1.1.1.1.2
    simpa [exOf] using this
  set E := A.envAt k g st.data with hE
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hkeep1 := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc hspec hPc hi hok
    (Rc := fun a => (σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
        a ≠ b + BitVec.ofNat 64 i)
    (H' := Hv m0) (P' := Pq rt σ S m0 B Q') ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) fun h => h
  intro st2 hq
  obtain ⟨hpost, hdf2⟩ := hQc st2.data hq
  have hkeep2 : Keeps σ S m0 st2.data.dmem := fun a ha =>
    (hpost.2.2.2.1 a fun h => by
      rcases h with h | h | h | h
      · exact ha.2.1 h
      · exact ha.2.2.1 (callee_scratch hpre hS' hrsp h).2.2
      · exact ha.2.2.2 (hG a h)
      · have := hk01.getRt ha.2.1 ha.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this).trans (hkeep1 a ha)
  obtain ⟨hreg, hba, hal, hQ'⟩ := hB st2.data hq hkeep2 hpost.2.2.2.1
  have e17 : gC σ' res [] E st2.data 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [gC_low hres (by decide), fixed_sv hfx (by decide), ← base17 hA]
    rfl
  refine ⟨call_eff hpre hS hS' hregA hk1 hk01 hA.wf hrsp hG hpost hcl,
    (fun cc hcc => by cases hcc), fresh_of hpre hS (hk01.trans_rt hpost.keep (fun _ h => h) fun _ h => .inl h) hreg hba,
    hal, (fun q hq => by rw [hbd] at hq; cases hq), (fun a h => ?_),
    hdf2, hpost.2.1, hreg, hba, hQ'⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, rest⟩ := h
        obtain rfl := hcA.2 q hq
        exact .inl (frameByte_dirty hpre hS hcB hdB e17
          (dirty_frame hA hcA ⟨_, List.mem_singleton_self _, rest⟩))
      · rcases writable_cases hA hcA hregA.bornVS h with h | h
        · exact .inl (frameByte_dirty hpre hS hcB hdB e17 h)
        · exact .inr (.inl h)
    · exact .inr (.inl (hclv a h))
  · exact .inr (.inl h)

/-! ## A call's written ranges over the born regions -/

/-- A byte of a born region is in the call's ranges `clim` when they cover each born region whole. -/
theorem inLim_born {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {clim : List (Nat × Nat × Nat)}
    (hwf : (A.envAt k g d).WFRo) (hcl : ∀ r ∈ A.born, ∃ n, (r, 0, n) ∈ clim ∧ Cfg.sizeAt A.toCut r ≤ n)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (A.regions g)[r]? = some (b, n)) (hb : r ∈ A.born)
    {i : Nat} (hi : i < n) : InLim (A.envAt k g d) clim (b + BitVec.ofNat 64 i) := by
  obtain ⟨n', hq, hn'⟩ := hcl r hb
  have hnw := hwf.noWrap r b n hr
  have hsz : Cfg.sizeAt A.toCut r = n := sizeAt_of hr
  exact ⟨(r, 0, n'), hq, b, n, hr, by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩

/-- A byte of the call's ranges over born regions is `v`'s or the scratch's. -/
theorem inLim_vs {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {clim : List (Nat × Nat × Nat)}
    (hwf : (A.envAt k g d).WFRo) (hb : BornVS m0 A g)
    (hcl : ∀ q ∈ clim, q.1 ∈ A.born ∧ q.2.2 ≤ Cfg.sizeAt A.toCut q.1)
    {a : BitVec 64} (h : InLim (A.envAt k g d) clim a) : VS m0 a := by
  obtain ⟨q, hq, b, sz, hbq, h1, h2⟩ := h
  have hbq' : (A.regions g)[q.1]? = some (b, sz) := hbq
  have hnw := hwf.noWrap q.1 b sz hbq
  have hsz : Cfg.sizeAt A.toCut q.1 = sz := sizeAt_of hbq'
  have hq2 := (hcl q hq).2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hb q.1 (hcl q hq).1 b sz hbq' i hi

/-! ## Leaves that write the frame only -/

/-- A leaf that writes only the frame keeps `v`'s and the scratch's bytes. -/
theorem frame_kept (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st (rtRel σ.own)) (hc : FrameCut A)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 128)] = true)
    {a : BitVec 64} (ha : VS m0 a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  hm.sameOutside_within hA.wf hw a fun h =>
    (VS.ok hpre ha).2.1 ((dirty_frame hA hc h).ok hpre hS).1

/-- `Sub` across a change of memory that keeps `v`'s bytes. -/
theorem Sub.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A cur B : List Nat}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : Sub m0 sizes xs A cur B g d)
    (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) : Sub m0 sizes xs A cur B g d' := by
  obtain ⟨e22, e23, hv, hperm, hks⟩ := h
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  exact ⟨e22, e23, StackOffsets.UsizesAt.of_eq hv fun i hi => hk _ (v_vs hpre (by omega)), hperm, hks⟩

/-- `LF` across a change of memory that keeps `v`'s bytes. -/
theorem LF.keep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {L' ℓ : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : LF L' ℓ m0 sizes xs A cur B e c g d)
    (hk : ∀ a, VS m0 a → d'.dmem.get? a = d.dmem.get? a) : LF L' ℓ m0 sizes xs A cur B e c g d' :=
  ⟨h.1, h.2.1.keep hpre hk, h.2.2⟩

/-- The frame's base from RSP at a call. -/
theorem rsp_at {rel : Option (BitVec 64 → Prop)} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st rel)
    (hc : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [base_of (B := A) (j := 17) (n := 136) hc.1, base17 hA]
  exact BitVec.add_zero _

omit [Host] in
/-- The frame alone. -/
theorem d0_regsOk {g : Nat → BitVec 64} (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) :
    RegsOk σ S m0 d0 g ∧ BornApart d0 g := by
  refine ⟨fun r b n hbr => ?_, fun r _ _ _ _ _ _ hr => by cases hr⟩
  match r, hbr with
  | 0, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact e17 ▸ frame_regionOk (by decide) (by decide)
  | r + 1, hbr => cases hbr

/-- **`v` sorted when `cur` is**: a callee that writes `cur`'s words, the scratch, the runtime's
memory and its stack, and leaves `cur` sorted. -/
theorem sorted_of_cur (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {S' : Nat} (hS' : S' + 128 ≤ S)
    {d1 d2 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128)
    (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem) {A cur B : List Nat} (h0 : 0 < cur.length)
    (hv : UsizesAt d1.dmem (reg m0 .rdi) (A ++ cur ++ B)) (hperm : (A ++ cur ++ B).Perm xs)
    (hks : keySort sizes xs = A ++ keySort sizes cur ++ B)
    (hso : SameOutside d1.dmem d2.dmem (fun a => σ.own a ∨ scratch d1 S' a ∨
      (InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (8 * cur.length) a ∨
        InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a) ∨ (d1.dmem.get? a).isNone))
    (hs : UsizesAt d2.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) (keySort sizes cur)) :
    UsizesAt d2.dmem (reg m0 .rdi) (keySort sizes xs) := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  rw [hks]
  refine usizes_mid hv (keySort_perm sizes cur).length_eq (fun i hi hout => ?_) hs
  simp only [List.length_append] at hi hout
  refine v_out_kept hpre hso hk (a := A.length) (m := cur.length) h0 (by omega) (fun x h => ?_)
    (by omega) (by omega)
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl (callee_scratch hpre hS' hd h).2.2)
  · rcases h with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-! ## The loop's head -/

/-- **`md`'s regions**: `rs0`, `cur`'s three candidates (born), their sizes' words. -/
theorem md_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (h8 : 8 ≤ cur.length)
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length))
    (e45 : g 45 = g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))))
    (e46 : g 46 = g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))))
    (e47 : g 47 = szA sp (cur.getD 0 0)) (e48 : g 48 = szA sp (cur.getD (4 * (cur.length / 8)) 0))
    (e49 : g 49 = szA sp (cur.getD (7 * (cur.length / 8)) 0)) :
    RegsOk σ S m0 md g ∧ BornApart md g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e22, show reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) =
        reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) + BitVec.ofNat 64 (8 * 0) by simp]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e45, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e46, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e47]; exact size_regionOk hpre (by decide) (by decide) (hw 0 (by omega))
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e48]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | 10, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e49]; exact size_regionOk hpre (by decide) (by decide) (hw _ (by omega))
    | r + 11, hbr => cases hbr
  · simp only [md, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    have hv : ∀ j j' : Nat, j < j' → j' < cur.length →
        Apart (g 22 + BitVec.ofNat 64 (8 * j)) (8 * 1) (g 22 + BitVec.ofNat 64 (8 * j')) (8 * 1) :=
      fun j j' hj hj' => by
        rw [e22, cur_addr, cur_addr]
        exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
    rcases hr with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;>
      (try exact absurd hlt (by decide)) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    · show Apart (g 22) 8 (g 45) 8
      rw [e45]; simpa using hv 0 (4 * (cur.length / 8)) (by omega) (by omega)
    · show Apart (g 22) 8 (g 46) 8
      rw [e46]; simpa using hv 0 (7 * (cur.length / 8)) (by omega) (by omega)
    · show Apart (g 45) 8 (g 46) 8
      rw [e45, e46]; simpa using hv (4 * (cur.length / 8)) (7 * (cur.length / 8)) (by omega) (by omega)

/-- `v`'s and the scratch's bytes across a call that writes neither. -/
theorem vs_kept_call (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {S' : Nat} (hS' : S' + 128 ≤ S)
    {d1 d2 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d1.dmem)
    {G : BitVec 64 → Prop} (hG : ∀ a, VS m0 a → ¬G a)
    (hso : SameOutside d1.dmem d2.dmem
      (fun a => σ.own a ∨ scratch d1 S' a ∨ G a ∨ (d1.dmem.get? a).isNone))
    {a : BitVec 64} (ha : VS m0 a) : d2.dmem.get? a = d1.dmem.get? a :=
  hso a fun h => by
    rcases h with h | h | h | h
    · exact (VS.ok hpre ha).1 h
    · exact (VS.ok hpre ha).2.1 (callee_scratch hpre hS' hd h).2.2
    · exact hG a ha h
    · have := hk.getRt (VS.ok hpre ha).1 (VS.mapped hpre ha)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- `lp` to `dc`, the limit `0`. -/
theorem lp_dc (hS : 200 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own))
    (hm : Match (lp.envAt k g st.data) wLp.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + dc.i)) :
    At2 k m0 128 (Out σ S m0) (Hv m0) dc (Pq rt σ S m0 dc (LF L ℓ m0 sizes xs A cur B e c))
      (gOf [] (lp.envAt k g st.data)) st' (rtRel σ.own) := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, hreg, -, ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩, e45, e46⟩ := hA.p
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn8 : 8 * cur.length ≤ 2 ^ 64 := by omega
  have hn64 : cur.length < 2 ^ 64 := by omega
  have h0 : 0 < cur.length := by omega
  have e17 := base17 hA
  have hkeep := keeps_at hpre hS128 hA frameCut_lp
  have hslen := slen_lt hpre
  obtain ⟨e18, e19, e20, e21, e42⟩ := hclo
  set E := lp.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length ∧ cur.getD j 0 < 2 ^ 64 := fun j hj =>
    cur_word hpre hperm (getD_mem hj)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD 0 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * 0), 8) by simp; rfl) hvc
      (by omega)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))), 8)
      by rw [← e45]; rfl) hvc (by omega)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (cur.getD (7 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[7]? = some (g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))), 8)
      by rw [← e46]; rfl) hvc (by omega)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl e21 hkeep
  have Lsp : E.load 4 0 8 = sp := load_sp hpre rfl e21 hkeep
  have h23 : E.vars 23 = BitVec.ofNat 64 cur.length := e23
  have hc25 := cond_lim0 (E := E) e25 hℓ
  have hc64 := cond_lt64 (E := E) h23 hn64
  have hk1 : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha => frame_kept hpre hS128 hA frameCut_lp hm wrLp.1 (a := a) ha
  have hk' := keeps_leaf hpre hS128 hA frameCut_lp hreg.bornVS hm (ww_of_edgeOkF okLpDc).1
  have hclo' : Clo m0 e c (gOf [] E) := ⟨e18, e19, e20, e21, e42⟩
  obtain ⟨hreg', hba'⟩ := rs0_regsOk hpre (B := dc) (g := gOf [] E) rfl (by decide) rfl e17 hclo'
  exact (next_at hpre hS128 hA frameCut_lp frameCut_dc (by decide) hm hpc okLpDc
    hreg' hba' (clos2_al hpre rfl e17 hclo' hk') (fun q hq => by cases hq)
    ⟨hclo', Sub.keep hpre (⟨e22, e23, hv, hperm, hks⟩ : Sub m0 sizes xs A cur B g st.data)
      fun a ha => hk1 a ha, h33, e25, hℓ, hℓL, hanc⟩)

/-- `lp` to `median3_rec`, from `64` words. -/
theorem lp_m3 (hS : 200 ≤ S) (h3 : Median3Spec rt (S - 128)) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own))
    (hm : Match (lp.envAt k g st.data) wLp.S1 st'.data)
    (hpc : st'.pc = Kraken.Labels.label! median3Label ∧ retOf st'.data = Host.addrOf (k + 82))
    (h64 : 64 ≤ cur.length)
    (hℓ0 : 1 ≤ ℓ) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) m3r
        (Pq rt σ S m0 m3r (PM3 L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own)) ∨ AtStop st) st' := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, hreg, -, ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩, e45, e46⟩ := hA.p
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn8 : 8 * cur.length ≤ 2 ^ 64 := by omega
  have hn64 : cur.length < 2 ^ 64 := by omega
  have h0 : 0 < cur.length := by omega
  have e17 := base17 hA
  have hkeep := keeps_at hpre hS128 hA frameCut_lp
  have hslen := slen_lt hpre
  obtain ⟨e18, e19, e20, e21, e42⟩ := hclo
  set E := lp.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length ∧ cur.getD j 0 < 2 ^ 64 := fun j hj =>
    cur_word hpre hperm (getD_mem hj)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD 0 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * 0), 8) by simp; rfl) hvc
      (by omega)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))), 8)
      by rw [← e45]; rfl) hvc (by omega)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (cur.getD (7 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[7]? = some (g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))), 8)
      by rw [← e46]; rfl) hvc (by omega)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl e21 hkeep
  have Lsp : E.load 4 0 8 = sp := load_sp hpre rfl e21 hkeep
  have h23 : E.vars 23 = BitVec.ofNat 64 cur.length := e23
  have hc25 := cond_lim0 (E := E) e25 hℓ
  have hc64 := cond_lt64 (E := E) h23 hn64
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a8⟩ := argsLpM3
  have hk1 : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha => frame_kept hpre hS128 hA frameCut_lp hm wrLp.2.1 (a := a) ha
  have hrsp1 := rsp_at hA frameCut_lp hm a1
  have hww := (ww_of_callOk2 okLpM3).1
  have hkeep1 := keeps_leaf hpre hS128 hA frameCut_lp hreg.bornVS hm hww
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hv1 : UsizesAt st'.data.dmem (reg m0 .rdi) (A ++ cur ++ B) :=
    StackOffsets.UsizesAt.of_eq hv fun i hi =>
      hk1 _ (v_vs hpre (by simp only [List.length_append] at hi; omega))
  have rdi1 : reg st'.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) :=
    (hm.regs .rdi _ a2).trans e22
  have rsi1 : reg st'.data .rsi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) +
      BitVec.ofNat 64 (8 * (4 * (cur.length / 8))) := by
    exact (hm.regs .rsi _ a3).trans (ev_vBS e22 h23 hn8)
  have rdx1 : reg st'.data .rdx = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) +
      BitVec.ofNat 64 (8 * (7 * (cur.length / 8))) := by
    exact (hm.regs .rdx _ a4).trans (ev_vCS e22 h23 hn8)
  have rcx1 : reg st'.data .rcx = BitVec.ofNat 64 (cur.length / 8) := by
    exact (hm.regs .rcx _ a5).trans (ev_shr3 (a := .var 23) h23 hn64)
  have r81 : reg st'.data .r8 = e := (hm.regs .r8 _ a8).trans (load_e hpre rfl e19 hkeep)
  have hS' : S - 128 + 128 ≤ S := by omega
  refine Eventually.mono (call_atR hpre hS128 hS' hA frameCut_lp frameCut_m3r (by decide) rfl hm hrsp1
    hpc (h3 σ sizes cur (reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) c sp)
    (median3_pre hpre hS' hrsp1 hk01 (inv_leaf hpre hS128 hA frameCut_lp hreg.bornVS hm hww hinv)
      ((Coarsen.df_leaf hm).trans hdf) hkeep1 (by omega) hv1 hperm rdi1 rsi1 rdx1 rcx1 r81) rfl okLpM3
    (G := fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ _ _ _ h => h.elim)
    (fun a h => inLim_vs hA.wf hreg.bornVS (by decide) h) (fun d2 h => ⟨h.1, h.2.2⟩)
    fun d2 hq hkeep2 hso => ?_) fun st2 h => h
  set g'' := gC σLpM3 [(Reg64.rax, 26)] [] E d2
  have hclo'' : Clo m0 e c g'' := ⟨e18, e19, e20, e21, e42⟩
  have e53 : g'' 53 = e := load_e hpre rfl e19 hkeep
  obtain ⟨hreg'', hba''⟩ := rs0_regsOk hpre (B := m3r) (g := g'') rfl (by decide) rfl e17 hclo''
  refine ⟨hreg'', hba'', fun q hq => ?_, ⟨hclo'', ⟨e22, e23, StackOffsets.UsizesAt.of_eq hv1
    fun i hi => vs_kept_call hpre hS' hrsp1 hk01 (fun _ _ h => h) hso
      (v_vs hpre (by simp only [List.length_append] at hi; omega)), hperm, hks⟩, h33, e25, hℓ, hℓL,
    hanc⟩, hℓ0, ?_, e53⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := m3r) (g := g'') rfl e17 hclo'' hkeep2 q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      show g'' 53 = (m3r.envAt k g'' d2).base 3 + BitVec.ofInt 64 0
      rw [base_of (B := m3r) (r := 3) (j := 20) (n := 8) rfl, e53, show g'' 20 = e from e20]
      exact (BitVec.add_zero _).symm
  · obtain ⟨i, hi, hrax⟩ := hq.2.1
    exact ⟨i, hi, by show reg d2 .rax = _; rw [hrax, off]; exact congrArg (· + _) e22.symm⟩

/-- `lp` to `md`, below `64` words. -/
theorem lp_md (hS : 200 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own))
    (hm : Match (lp.envAt k g st.data) wLp.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + md.i))
    (h64 : cur.length < 64) (hℓ0 : 1 ≤ ℓ) :
    At2 k m0 128 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMD L ℓ m0 sizes xs A cur B e c sp))
      (gOf σLpMd (lp.envAt k g st.data)) st' (rtRel σ.own) := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, hreg, -, ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩, e45, e46⟩ := hA.p
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn8 : 8 * cur.length ≤ 2 ^ 64 := by omega
  have hn64 : cur.length < 2 ^ 64 := by omega
  have h0 : 0 < cur.length := by omega
  have e17 := base17 hA
  have hkeep := keeps_at hpre hS128 hA frameCut_lp
  have hslen := slen_lt hpre
  obtain ⟨e18, e19, e20, e21, e42⟩ := hclo
  set E := lp.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length ∧ cur.getD j 0 < 2 ^ 64 := fun j hj =>
    cur_word hpre hperm (getD_mem hj)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD 0 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * 0), 8) by simp; rfl) hvc
      (by omega)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))), 8)
      by rw [← e45]; rfl) hvc (by omega)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (cur.getD (7 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[7]? = some (g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))), 8)
      by rw [← e46]; rfl) hvc (by omega)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl e21 hkeep
  have Lsp : E.load 4 0 8 = sp := load_sp hpre rfl e21 hkeep
  have h23 : E.vars 23 = BitVec.ofNat 64 cur.length := e23
  have hc25 := cond_lim0 (E := E) e25 hℓ
  have hc64 := cond_lt64 (E := E) h23 hn64
  have hk1 : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha => frame_kept hpre hS128 hA frameCut_lp hm wrLp.2.2.2 (a := a) ha
  have hk' := keeps_leaf hpre hS128 hA frameCut_lp hreg.bornVS hm (ww_of_edgeOkF okLpMd).1
  set g' := gOf σLpMd E with hg'
  have hclo' : Clo m0 e c g' := ⟨e18, e19, e20, e21, load_c hpre rfl e20 hkeep⟩
  have Lsp' : (Sym.load 4 0 8).eval E = sp := Lsp
  have e47 : g' 47 = szA sp (cur.getD 0 0) := by
    show (add64 (.load 4 0 8) (.bin .mul .W64 (.load 5 0 8) (.lit 8))).eval E = _
    rw [ev_add, ev_mulLit (a := .load 5 0 8) L5, Lsp', BitVec.ofNat_mul]
  have e48 : g' 48 = szA sp (cur.getD (4 * (cur.length / 8)) 0) := by
    show (add64 (.load 4 0 8) (.bin .mul .W64 (.load 6 0 8) (.lit 8))).eval E = _
    rw [ev_add, ev_mulLit (a := .load 6 0 8) L6, Lsp', BitVec.ofNat_mul]
  have e49 : g' 49 = szA sp (cur.getD (7 * (cur.length / 8)) 0) := by
    show (add64 (.load 4 0 8) (.bin .mul .W64 (.load 7 0 8) (.lit 8))).eval E = _
    rw [ev_add, ev_mulLit (a := .load 7 0 8) L7, Lsp', BitVec.ofNat_mul]
  obtain ⟨hreg', hba'⟩ := md_regs hpre (g := g') hperm (by omega) hclo' e17 e22 e45 e46 e47 e48 e49
  have hpg : PMD L ℓ m0 sizes xs A cur B e c sp g' st'.data :=
    ⟨⟨⟨hclo', Sub.keep hpre (⟨e22, e23, hv, hperm, hks⟩ : Sub m0 sizes xs A cur B g st.data)
      fun a ha => hk1 a ha, h33, e25, hℓ, hℓL, hanc⟩, e45, e46⟩, h64, hℓ0, Lsl, e47, e48, e49, L5, L6⟩
  refine (next_at hpre hS128 hA frameCut_lp frameCut_md (by decide) hm
    hpc okLpMd hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq) hpg)
  have hvc' : UsizesAt st'.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hpg.1.1.2.1.2.2.1).1).2
  set E' := md.envAt k g' st'.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have Lsp'' : (Sym.load 4 0 8).eval E' = sp := load_sp hpre (B := md) (g := g') rfl e21 hk'
  change q ∈ (clos2 ++ _) ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := md) (g := g') rfl e17 hclo' hk' q hq
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  all_goals rcases hq with hq | hq | hq
  · subst hq
    show g' 22 = E'.base 5 + BitVec.ofInt 64 0
    rw [base_of (B := md) (r := 5) (j := 22) (n := 8) rfl, z0, BitVec.add_zero]
  · subst hq
    show vBS.eval E' = E'.base 6 + BitVec.ofInt 64 0
    rw [base_of (B := md) (r := 6) (j := 45) (n := 8) rfl, z0, BitVec.add_zero,
      ev_vBS (E := E') rfl h23 hn8]
    exact e45.symm
  · subst hq
    show vCS.eval E' = E'.base 7 + BitVec.ofInt 64 0
    rw [base_of (B := md) (r := 7) (j := 46) (n := 8) rfl, z0, BitVec.add_zero,
      ev_vCS (E := E') rfl h23 hn8]
    exact e46.symm
  · subst hq
    show (szL (.var 50)).eval E' = E'.base 8 + BitVec.ofInt 64 0
    have L50 : (Sym.var 50).eval E' = BitVec.ofNat 64 (cur.getD 0 0) := L5
    rw [base_of (B := md) (r := 8) (j := 47) (n := 8) rfl, z0, BitVec.add_zero, szL, ev_add, mul8,
      ev_mulLit L50, Lsp'', e47, BitVec.ofNat_mul]
  · subst hq
    show (szL (.var 51)).eval E' = E'.base 9 + BitVec.ofInt 64 0
    have L51 : (Sym.var 51).eval E' = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0) := L6
    rw [base_of (B := md) (r := 9) (j := 48) (n := 8) rfl, z0, BitVec.add_zero, szL, ev_add, mul8,
      ev_mulLit L51, Lsp'', e48, BitVec.ofNat_mul]
  · subst hq
    have L7' : E'.load 7 0 8 = BitVec.ofNat 64 (cur.getD (7 * (cur.length / 8)) 0) :=
      Sort4.load_elem (show E'.regions[7]? = some (g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8))), 8)
        by rw [← e46]; rfl) hvc' (by omega)
    show (szL (.load 7 0 8)).eval E' = E'.base 10 + BitVec.ofInt 64 0
    rw [base_of (B := md) (r := 10) (j := 49) (n := 8) rfl, z0, BitVec.add_zero, szL, ev_add, mul8,
      ev_mulLit (a := .load 7 0 8) L7', Lsp'', e49,
      BitVec.ofNat_mul]

/-- **The loop's head**: at the limit `0` to eager `drift::sort`'s call (`dc`); from `64` words
`median3_rec` picks the pivot (`m3r`); below, the three candidates are indices of `sizes` (their
bounds checks' panics refuted, `md`). -/
theorem lp_step (hp : Placed code k) (hS : 200 ≤ S) (h3 : Median3Spec rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ : Nat} {A cur B : List Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) dc (Pq rt σ S m0 dc (LF L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) m3r
        (Pq rt σ S m0 m3r (PM3 L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) md (Pq rt σ S m0 md (PMD L ℓ m0 sizes xs A cur B e c sp)) g st (rtRel σ.own)) ∨
      AtStop st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, ⟨⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, -⟩, e45, -⟩⟩ := hA.p
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnwv
  rw [hn] at hnwv
  have hn64 : cur.length < 2 ^ 64 := by omega
  have h0 : 0 < cur.length := by omega
  have hkeep := keeps_at hpre hS128 hA frameCut_lp
  have hslen := slen_lt hpre
  set E := lp.envAt k g st.data with hE
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length ∧ cur.getD j 0 < 2 ^ 64 := fun j hj =>
    cur_word hpre hperm (getD_mem hj)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD 0 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * 0), 8) by simp; rfl) hvc
      (by omega)
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (cur.getD (4 * (cur.length / 8)) 0) :=
    Sort4.load_elem (show E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))), 8)
      by rw [← e45]; rfl) hvc (by omega)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl hclo.2.2.2.1 hkeep
  have hc25 := cond_lim0 (E := E) e25 hℓ
  have hc64 := cond_lt64 (E := E) (show E.vars 23 = _ from e23) hn64
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLp
    ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ⟨_, lp_dc hS hpre hA hm hpc⟩),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- from `64` words: `median3_rec`
    have h64 : 64 ≤ cur.length := by
      have := hc.1
      change (!(SBool.cmp .ult .W64 (.var 23) (.lit 64)).eval E) = true at this
      rw [hc64] at this
      simpa using this
    have hℓ0 : 1 ≤ ℓ := by
      have := hc.2.1
      change (SBool.cmp .eq .W32 (.bin .and .W32 (.var 25) (.var 25)) (.lit 0)).eval E = false at this
      rw [hc25] at this
      simp at this
      omega
    exact Eventually.mono (lp_m3 hS h3 hpre hA hm hpc h64 hℓ0)
      fun st2 h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))
  · -- `cur[0]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (E.load 4 8 8).toNat
    rw [L5, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw 0 h0).2,
      Nat.mod_eq_of_lt hslen]
    exact (hw 0 h0).1
  · -- `cur[4 (n / 8)]`'s bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 6 0 8).toNat < (E.load 4 8 8).toNat
    rw [L6, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw _ (by omega)).2,
      Nat.mod_eq_of_lt hslen]
    exact (hw _ (by omega)).1
  · -- below `64` words: the candidates' sizes
    have h64 : cur.length < 64 := by
      have := hc.2.2.1
      change (!(SBool.cmp .ult .W64 (.var 23) (.lit 64)).eval E) = false at this
      rw [hc64] at this
      simpa using this
    have hℓ0 : 1 ≤ ℓ := by
      have := hc.2.2.2.1
      change (SBool.cmp .eq .W32 (.bin .and .W32 (.var 25) (.var 25)) (.lit 0)).eval E = false at this
      rw [hc25] at this
      simp at this
      omega
    exact .done _ (.inr (.inr (.inl ⟨_, lp_md hS hpre hA hm hpc h64 hℓ0⟩)))

/-- **Eager `drift::sort` at the limit `0`**: it sorts `cur`, so `v` holds `keySort xs` (`d0`). -/
theorem dc_step (hp : Placed code k) (hS : 200 ≤ S) {Sd : Nat} (hSd : Sd + 128 ≤ S)
    (hdr : DriftSortSpec rt Sd true) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {ℓ : Nat}
    {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) dc (Pq rt σ S m0 dc (LF L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) d0 (Pq rt σ S m0 d0 (PD0 m0 sizes xs)) g st (rtRel σ.own)) ∨
      AtStop st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, hreg, -, ⟨hclo, ⟨e22, e23, hv, hperm, hks⟩, h33, -⟩⟩ := hA.p
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have h0 : 0 < cur.length := by omega
  have e17 := base17 hA
  have hkeep := keeps_at hpre hS128 hA frameCut_dc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDc ⟨rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a8, a9⟩ := argsDcD0
  have hk1 : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha => frame_kept hpre hS128 hA frameCut_dc hm wrDc (a := a) ha
  have hrsp1 := rsp_at hA frameCut_dc hm a1
  have hww := (ww_of_callOk2 okDcD0).1
  have hkeep1 := keeps_leaf hpre hS128 hA frameCut_dc hreg.bornVS hm hww
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hv1 : UsizesAt st'.data.dmem (reg m0 .rdi) (A ++ cur ++ B) :=
    StackOffsets.UsizesAt.of_eq hv fun i hi =>
      hk1 _ (v_vs hpre (by simp only [List.length_append] at hi; omega))
  have rdi1 : reg st'.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) :=
    (hm.regs .rdi _ a2).trans e22
  have rsi1 : reg st'.data .rsi = BitVec.ofNat 64 cur.length := (hm.regs .rsi _ a3).trans e23
  have rdx1 : reg st'.data .rdx = reg m0 .rdx := (hm.regs .rdx _ a4).trans (hA.fixed.regs .rdx)
  have rcx1 : reg st'.data .rcx = reg m0 .rcx := (hm.regs .rcx _ a5).trans (hA.fixed.regs .rcx)
  have r81 : reg st'.data .r8 = 1#64 := hm.regs .r8 _ a8
  have r91 : reg st'.data .r9 = e := (hm.regs .r9 _ a9).trans (load_e hpre rfl hclo.2.1 hkeep)
  refine call_at hpre hS128 hSd hA frameCut_dc frameCut_d0 (by decide) rfl hm hrsp1
    hpc (hdr σ sizes cur c sp)
    (drift_pre hpre hSd hrsp1 hk01 (inv_leaf hpre hS128 hA frameCut_dc hreg.bornVS hm hww hinv)
      ((Coarsen.df_leaf hm).trans hdf) hkeep1 h0 hv1 hperm rdi1 rsi1 rdx1 rcx1
      (by rw [r81]; decide) r91) rfl okDcD0
    (G := fun a => InRange (reg st'.data .rdi) (8 * cur.length) a ∨
      InRange (reg st'.data .rdx) (8 * (reg st'.data .rcx).toNat) a)
    (fun a h => by
      rw [rdi1, rdx1, rcx1] at h
      rcases h with h | h
      · exact vs_of_within hpre h0 (by omega) h
      · exact .inr h)
    (fun r _ _ _ hb => absurd hb List.not_mem_nil) (fun a ⟨_, hq, _⟩ => by cases hq)
    (fun d2 h => ⟨h.1, h.2.2⟩) (d0_regsOk (σ := σ) (S := S) e17).1 (d0_regsOk (σ := σ) (S := S) e17).2 (fun _ _ q hq => by cases hq)
    fun d2 hq _ hso => ?_
  show UsizesAt d2.dmem (reg m0 .rdi) (keySort sizes xs)
  refine sorted_of_cur hpre hSd hrsp1 hk01 h0 hv1 hperm hks (fun a ha => hso a fun h => ha ?_)
    (by rw [← rdi1]; exact hq.2.1)
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rw [rdi1, rdx1, rcx1] at h; exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
