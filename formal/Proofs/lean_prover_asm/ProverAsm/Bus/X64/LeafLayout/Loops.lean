module

public import ProverAsm.Bus.X64.LeafLayout.Pm
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeafLayout.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`: the copy loops

`v16_step`: sixteen kappas copied (`vmovsd`/`vmovlhps` pairs), then the loop again, or at its end the four-block loop
(more than four blocks left) or the scalar loop. `v4_step`: four copied, then the loop again or the scalar loop.
`v1_step`: one copied, then the loop again or, every kappa copied, the call of `stack_offsets`.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine add64)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

sym_walk wV16 := run code (jumpTable code) cuts v16.i v16.S
sym_walk wV4 := run code (jumpTable code) cuts v4.i v4.S
sym_walk wV1 := run code (jumpTable code) cuts v1.i v1.S

/-- Block `x`'s address: `r12 + 40 x` (`lea (x, x, 4)`, `lea (r12, ·, 8)`). -/
def blkS (x : Sym) : Sym :=
  .bin .add .W64 (.var 4) (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 4))) (.lit 8))

/-- The buffer's word `x`. -/
def dstOf (x : Sym) : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 x (.lit 8))

/-- The edge from `v16` to itself: sixteen blocks further. -/
def σVV : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.lit 16) (.var 24)), (26, .bin .add .W64 (.lit 640) (.var 26)),
    (22, .bin .add .W64 (.lit 640) (.var 22)), (23, dstOf (.bin .add .W64 (.lit 16) (.var 24)))]

/-- The edge from a vector loop's end (RAX, ghost 25) to `v1`. -/
def σTo1 : List (Nat × Sym) :=
  [(24, .var 25), (26, .bin .add .W64 (.lit 24) (blkS (.var 25))), (22, .bin .add .W64 (.lit 24) (blkS (.var 25))),
    (23, dstOf (.var 25))]

/-- The edge from `v16`'s end to `v4`: the four-block loop's end. -/
def σV4 : List (Nat × Sym) :=
  [(24, .var 25), (25, .bin .sub .W64 (.var 3) (remS 3 4)), (26, .bin .add .W64 (.lit 144) (blkS (.var 25))),
    (22, blkS (.var 25)), (23, dstOf (.var 25))]

/-- The edge from `v4` to itself: four blocks further. -/
def σ44 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.lit 4) (.var 24)), (26, .bin .add .W64 (.lit 160) (.var 26)),
    (22, .bin .add .W64 (.lit 160) (.var 22)), (23, dstOf (.bin .add .W64 (.lit 4) (.var 24)))]

/-- The edge from `v1` to itself: one block further. -/
def σ11 : List (Nat × Sym) :=
  [(24, .bin .add .W64 (.var 24) (.lit 1)), (26, .bin .add .W64 (.lit 40) (.var 26)),
    (22, .bin .add .W64 (.lit 40) (.var 26)), (23, dstOf (.bin .add .W64 (.var 24) (.lit 1)))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A loop cut's aliases at the cut: the words to store at the buffer's word `j`. -/
theorem dst_at (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) {W : Nat} (h5 : c.rs[5]? = some (23, W))
    (hal : c.S.aliases.lookup dstS = some (5, 0)) {j : Nat} (h24 : (g 24).toNat = j) (hj : 8 * j < 2 ^ 64) :
    g 23 = g 21 + BitVec.ofNat 64 (8 * j) := by
  have := hA.m.aliases dstS 5 0 hal
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g 23) (n := W)
    (by show (c.regions g)[5]? = _; rw [Cut.regions_get, h5]; rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  rw [← this]
  exact dst_eval h24 hj

/-- The other alias at the cut: RDX or RCX `d` bytes into region 4. -/
theorem rd_at (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) c P g st) {L : Nat} {d : Int}
    (h4 : c.rs[4]? = some (22, L)) (hal : c.S.aliases.lookup (.var 26) = some (4, d)) :
    g 26 = g 22 + BitVec.ofInt 64 d := by
  have := hA.m.aliases (.var 26) 4 d hal
  rwa [Env.base_eq (env := c.envAt k g st.data) (b := g 22) (n := L)
    (by show (c.regions g)[4]? = _; rw [Cut.regions_get, h4]; rfl)] at this

/-- **The vector loop**: sixteen kappas copied; the loop again, further, or the four-block or the scalar loop. -/
theorem v16_step (hp : Placed code k) (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v16 (PV16 rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v16 (PV16 rt σ0 m0 bs) g' st' ∧ (g 24).toNat < (g' 24).toNat) ∨
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v4 (PV4 rt σ0 m0 bs) g' st') ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v1 (PV1 rt σ0 m0 bs) g' st') st := by
  obtain ⟨j, ⟨hdf, h20, ⟨σ1, hbuf⟩, h24, h22, hC⟩, hj16, hjend, h25, h27⟩ := hA.p
  have hn40 := len40 hpre
  have h3 : (g 3).toNat = bs.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hr := remOf_pos 16 bs.length (by decide)
  have hend := remOf_dvd 16 bs.length
  have e23 := dst_at hA (W := 128) rfl (by decide) h24 (by omega)
  have e26 := rd_at hA (L := 640) (d := 624) rfl (by decide)
  have hb4 : (v16.envAt k g st.data).regions[4]? = some (reg m0 .rsi + BitVec.ofNat 64 (40 * j + 0), 640) := by
    show some (g 22, 640) = _; rw [h22]
  have hb5 : (v16.envAt k g st.data).regions[5]? = some (g 21 + BitVec.ofNat 64 (8 * j), 8 * 16) := by
    show some (g 23, 128) = _; rw [e23]
  have hold : ∀ i < 128, Hp σ0 m0 g (g 23 + BitVec.ofNat 64 i) := fun i hi => by
    rw [e23, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have e24 : (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 24)).toNat = j + 16 := by
    rw [add_toNat (by rw [BitVec.toNat_ofNat, h24]; omega), BitVec.toNat_ofNat, h24]; omega
  have hk := fun {st' : MachineState} {Sy : SState} (hm : Match (v16.envAt k g st.data) Sy st'.data) =>
    hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wV16 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 16) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have hne : ¬ (g 25).toNat = j + 16 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rwa [e24] at this
    have hlt : j + 32 ≤ bs.length - remOf 16 bs.length := by omega
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 640) (g 22) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 16) + 0) := by
      rw [h22, add_lit, show 40 * j + 0 + 640 = 40 * (j + 16) + 0 by omega]
    have e23' := dst_eval (x := g 21) e24 (by omega)
    refine .done _ (.inl ⟨_, hA.next (B := v16) hm hpc (σ := σVV) (p := 4) (lim := [(5, 0, 128)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 16) (L := 640) (o := 0) (by decide) (by omega)
        (congrArg (fun x => some (x, 640)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 16))) (W := 128) (by decide)
        (congrArg (fun x => some (x, 128)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 640) (g 26) =
          BinOp.apply .add .W64 (BitVec.ofNat 64 640) (g 22) + _
        rw [e26, add64, add64, BitVec.add_assoc]) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σVV) (ex := []) (B := v16) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 128) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 16, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, e24, e22, hC'⟩, by omega, hlt, h25, h27⟩,
      by show (g 24).toNat < (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 24)).toNat; rw [e24, h24]; omega⟩)
  · -- the scalar loop
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 16) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have hle : remOf 16 bs.length ≤ 4 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, Coarsen.envAt_vars] at this
      rw [le4_32 (by rw [h27]; omega), h27] at this
      simpa using this
    have heq : (g 25).toNat = j + 16 := by
      have := hc.2.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_false', decide_eq_true_eq] at this
      rwa [e24] at this
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 25) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 16) + 24) := by
      rw [blk_eval heq, add_lit, h4]
    have e23' := dst_eval (x := g 21) heq (by omega)
    refine .done _ (.inr (.inr ⟨_, hA.next (B := v1) hm hpc (σ := σTo1) (p := 4) (lim := [(5, 0, 128)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 16) (L := 8) (o := 24) (by decide) (by omega)
        (congrArg (fun x => some (x, 8)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 16))) (W := 8) (by decide)
        (congrArg (fun x => some (x, 8)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (BitVec.add_zero _).symm rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σTo1) (ex := []) (B := v1) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 128) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 16, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, heq, e22, hC'⟩, by omega⟩⟩))
  · -- the four-block loop
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 16) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have hgt : ¬ remOf 16 bs.length ≤ 4 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, Coarsen.envAt_vars] at this
      rw [le4_32 (by rw [h27]; omega), h27] at this
      simpa using this
    have heq : (g 25).toNat = j + 16 := by
      have := hc.2.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_false', decide_eq_true_eq] at this
      rwa [e24] at this
    have hr4 := remOf_pos 4 bs.length (by decide)
    have hrem : (remS 3 4).eval (v16.envAt k g st.data) = BitVec.ofNat 64 (remOf 4 bs.length) := by
      rw [remS, remSym (k := 2) (a := 3) (b := 4) (by decide) rfl rfl]; rw [Coarsen.envAt_vars, h3]
    have hremN : (BitVec.ofNat 64 (remOf 4 bs.length)).toNat = remOf 4 bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h4end : j + 16 + 4 ≤ bs.length - remOf 4 bs.length := by
      unfold remOf at hgt hr hjend h25 ⊢; split at hgt <;> split <;> omega
    have e22 : BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 25) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 16) + 0) := by
      rw [blk_eval heq, h4]; rfl
    have e23' := dst_eval (x := g 21) heq (by omega)
    refine .done _ (.inr (.inl ⟨_, hA.next (B := v4) hm hpc (σ := σV4) (p := 4) (lim := [(5, 0, 128)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 16) (L := 160) (o := 0) (by decide) (by omega)
        (congrArg (fun x => some (x, 160)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 16))) (W := 32) (by decide)
        (congrArg (fun x => some (x, 32)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 144) _ = _
        rw [add64, BitVec.add_comm]; rfl) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σV4) (ex := []) (B := v4) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 128) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 16, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, heq, e22, hC'⟩, by omega, h4end, ?_⟩⟩))
    show (BinOp.apply .sub .W64 (g 3) ((remS 3 4).eval (v16.envAt k g st.data))).toNat = _
    rw [hrem, sub_toNat (by rw [hremN, h3]; omega), hremN, h3]

/-- **The four-block loop**: four kappas copied; the loop again, further, or the scalar loop. -/
theorem v4_step (hp : Placed code k) (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v4 (PV4 rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v4 (PV4 rt σ0 m0 bs) g' st' ∧ (g 24).toNat < (g' 24).toNat) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v1 (PV1 rt σ0 m0 bs) g' st') st := by
  obtain ⟨j, ⟨hdf, h20, ⟨σ1, hbuf⟩, h24, h22, hC⟩, hj4, hjend, h25⟩ := hA.p
  have hn40 := len40 hpre
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hr := remOf_pos 4 bs.length (by decide)
  have hend := remOf_dvd 4 bs.length
  have e23 := dst_at hA (W := 32) rfl (by decide) h24 (by omega)
  have e26 := rd_at hA (L := 160) (d := 144) rfl (by decide)
  have hb4 : (v4.envAt k g st.data).regions[4]? = some (reg m0 .rsi + BitVec.ofNat 64 (40 * j + 0), 160) := by
    show some (g 22, 160) = _; rw [h22]
  have hb5 : (v4.envAt k g st.data).regions[5]? = some (g 21 + BitVec.ofNat 64 (8 * j), 8 * 4) := by
    show some (g 23, 32) = _; rw [e23]
  have hold : ∀ i < 32, Hp σ0 m0 g (g 23 + BitVec.ofNat 64 i) := fun i hi => by
    rw [e23, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have e24 : (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 24)).toNat = j + 4 := by
    rw [add_toNat (by rw [BitVec.toNat_ofNat, h24]; omega), BitVec.toNat_ofNat, h24]; omega
  have hk := fun {st' : MachineState} {Sy : SState} (hm : Match (v4.envAt k g st.data) Sy st'.data) =>
    hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wV4 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 4) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have hne : ¬ (g 25).toNat = j + 4 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rwa [e24] at this
    have hlt : j + 8 ≤ bs.length - remOf 4 bs.length := by omega
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 22) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 4) + 0) := by
      rw [h22, add_lit, show 40 * j + 0 + 160 = 40 * (j + 4) + 0 by omega]
    have e23' := dst_eval (x := g 21) e24 (by omega)
    refine .done _ (.inl ⟨_, hA.next (B := v4) hm hpc (σ := σ44) (p := 4) (lim := [(5, 0, 32)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 4) (L := 160) (o := 0) (by decide) (by omega)
        (congrArg (fun x => some (x, 160)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 4))) (W := 32) (by decide)
        (congrArg (fun x => some (x, 32)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 26) =
          BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 22) + _
        rw [e26, add64, add64, BitVec.add_assoc]) rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σ44) (ex := []) (B := v4) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 32) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 4, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, e24, e22, hC'⟩, by omega, hlt, h25⟩,
      by show (g 24).toNat < (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 24)).toNat; rw [e24, h24]; omega⟩)
  · -- the scalar loop
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 4) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have heq : (g 25).toNat = j + 4 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_false', decide_eq_true_eq] at this
      rwa [e24] at this
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 25) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 4) + 24) := by
      rw [blk_eval heq, add_lit, h4]
    have e23' := dst_eval (x := g 21) heq (by omega)
    refine .done _ (.inr ⟨_, hA.next (B := v1) hm hpc (σ := σTo1) (p := 4) (lim := [(5, 0, 32)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 4) (L := 8) (o := 24) (by decide) (by omega)
        (congrArg (fun x => some (x, 8)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 4))) (W := 8) (by decide)
        (congrArg (fun x => some (x, 8)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (BitVec.add_zero _).symm rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σTo1) (ex := []) (B := v1) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 32) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 4, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, heq, e22, hC'⟩, by omega⟩⟩)

/-- **The scalar loop**: one kappa copied; the loop again, further, or the call of `stack_offsets`. -/
theorem v1_step (hp : Placed code k) (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v1 (PV1 rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) v1 (PV1 rt σ0 m0 bs) g' st' ∧ (g 24).toNat < (g' 24).toNat) ∨
      ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) so (PSo rt σ0 m0 bs) g' st') st := by
  obtain ⟨j, ⟨hdf, h20, ⟨σ1, hbuf⟩, h24, h22, hC⟩, hjn⟩ := hA.p
  have hn40 := len40 hpre
  have e23 := dst_at hA (W := 8) rfl (by decide) h24 (by omega)
  have e26 := rd_at hA (L := 8) (d := 0) rfl (by decide)
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at e26
  have hb4 : (v1.envAt k g st.data).regions[4]? = some (reg m0 .rsi + BitVec.ofNat 64 (40 * j + 24), 8) := by
    show some (g 22, 8) = _; rw [h22]
  have hb5 : (v1.envAt k g st.data).regions[5]? = some (g 21 + BitVec.ofNat 64 (8 * j), 8 * 1) := by
    show some (g 23, 8) = _; rw [e23]
  have hold : ∀ i < 8, Hp σ0 m0 g (g 23 + BitVec.ofNat 64 i) := fun i hi => by
    rw [e23, addr_add]; exact (hbuf.2.2.1.2.2 (8 * j + i) (by omega)).1
  have e24 : (BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1)).toNat = j + 1 := by
    rw [add_toNat (by rw [BitVec.toNat_ofNat, h24]; omega), BitVec.toNat_ofNat, h24]
  have hk := fun {st' : MachineState} {Sy : SState} (hm : Match (v1.envAt k g st.data) Sy st'.data) =>
    hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wV1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 1) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have hne : ¬ bs.length = j + 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rwa [e24, show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx, (pre_parts hpre).2.2.2.1] at this
    have e22 : BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 26) =
        reg m0 .rsi + BitVec.ofNat 64 (40 * (j + 1) + 24) := by
      rw [e26, h22, add_lit, show 40 * j + 24 + 40 = 40 * (j + 1) + 24 by omega]
    have e23' := dst_eval (x := g 21) e24 (by omega)
    refine .done _ (.inl ⟨_, hA.next (B := v1) hm hpc (σ := σ11) (p := 4) (lim := [(5, 0, 8)])
      (by decide +kernel)
      (fresh_loop hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl (fun r hr => by interval_cases r <;> rfl)
        rfl rfl rfl (hk hm) (j := j + 1) (L := 8) (o := 24) (by decide) (by omega)
        (congrArg (fun x => some (x, 8)) e22)
        (b := g 21 + BitVec.ofNat 64 (8 * (j + 1))) (W := 8) (by decide)
        (congrArg (fun x => some (x, 8)) e23')
        (hbuf'.2.2.1.sub (by omega) (by decide)))
      (loop_aliases rfl rfl rfl (BitVec.add_zero _).symm rfl)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := σ11) (ex := []) (B := v1) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 8) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨j + 1, ⟨(Coarsen.df_leaf hm).trans hdf, h20, ⟨σ1, hbuf'⟩, e24, e22, hC'⟩, by omega⟩,
      by show (g 24).toNat < (BinOp.apply .add .W64 (g 24) (BitVec.ofNat 64 1)).toNat; rw [e24, h24]; omega⟩)
  · -- every kappa copied: the call of `stack_offsets`
    obtain ⟨hbuf', hC'⟩ := copy_leaf (K := 1) hpre hS hA (by decide) (by omega) (by decide) hb4 hb5 hm
      (by decide +kernel) (by decide +kernel) hbuf hC
    have heq : bs.length = j + 1 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, eq_iff, Coarsen.envAt_vars, Bool.not_eq_false', decide_eq_true_eq] at this
      rwa [e24, show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx, (pre_parts hpre).2.2.2.1] at this
    have hnw := hbuf'.2.2.1.2.1
    refine .done _ (.inr ⟨_, hA.next (B := so) hm hpc (σ := []) (p := 4) (lim := [(5, 0, 8)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => Coarsen.cov_blk (σ := []) (ex := []) (B := so) (r := 5) (fun _ _ => rfl)
        (by decide +kernel) (by decide +kernel) (b := g 23) (n := 8) rfl (Hb := Hp σ0 m0 _) hold h) .inr)
      ⟨(Coarsen.df_leaf hm).trans hdf, .inr ⟨by omega, ⟨σ1, hbuf'⟩, ?_⟩⟩⟩)
    refine ⟨by rw [List.length_map]; exact hnw, fun i hi => ?_⟩
    simp only [List.length_map] at hi
    rw [List.getElem_map]
    exact hC' i hi (by omega)

end

end

end ProverAsm.Bus.X64.LeafLayout
