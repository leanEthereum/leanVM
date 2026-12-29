module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Presort

/-!
# `quicksort`'s small sort: the 16-word presort

From `16` words the presort runs `sort8_stable` on each half: two `sort4_stable`s into the scratch
from its word `n`, then their merge into the half's words, first at `0` (`k1` to `k3`), then at
`n / 2` (`k3` to `k6`). At `k6` the first eight words of each half are sorted (`PP 8`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at `k2`: `k1`'s, the next four words sorted into the scratch's word `n + 4`. -/
def PK2 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PK1 m0 sizes xs e c g d ∧ Piece m0 d (xs.length + 4) (keySort sizes (W xs 4 4))

/-- The facts at `k3`: the first eight words sorted into the scratch's word `0`. -/
def PK3 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ 16 ≤ xs.length ∧ Piece m0 d 0 (keySort sizes (W xs 0 8))

/-- The facts at `k4`: `k3`'s, the second half's first four sorted into the scratch's word
`n + 8`. -/
def PK4 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PK3 m0 sizes xs e c g d ∧ Piece m0 d (xs.length + 8) (keySort sizes (W xs (xs.length / 2) 4))

/-- The facts at `k5`: `k4`'s, the second half's next four sorted into the scratch's word
`n + 12`. -/
def PK5 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PK4 m0 sizes xs e c g d ∧
    Piece m0 d (xs.length + 12) (keySort sizes (W xs (xs.length / 2 + 4) 4))

/-- The presort done: the first `p` words of each half sorted into the scratch's words `0` and
`n / 2`. -/
def PP [Kraken.Labels] (p : Nat) (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ p ≤ xs.length / 2 ∧ Piece m0 d 0 (keySort sizes (W xs 0 p)) ∧
    Piece m0 d (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))

/-- The facts at `k6`: the presort done with `8` words. -/
def PK6 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PP 8 m0 sizes xs e c g d ∧ 16 ≤ xs.length

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The small sort's values in an environment of a cut: `v`, the scratch, `8 n`, `8 (n / 2)`. -/
theorem sf_evals (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {d : MachineData} (hsf : SF m0 xs e c g d) (hg3 : g 3 = reg m0 .rdx) {B : Cut2}
    {d' : MachineData} :
    (Sym.var 22).eval (B.envAt k g d') = reg m0 .rdi ∧
      (Sym.var 3).eval (B.envAt k g d') = reg m0 .rdx ∧
      scrN.eval (B.envAt k g d') = reg m0 .rdx + BitVec.ofNat 64 (8 * xs.length) ∧
      (mul8 half).eval (B.envAt k g d') = BitVec.ofNat 64 (8 * (xs.length / 2)) := by
  obtain ⟨-, h22, h23, -, hN, -⟩ := hsf
  have h23' : (B.envAt k g d').vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, h23, rsi_eq hpre]
  refine ⟨h22, hg3, ?_, ?_⟩
  · show (add64 (.var 3) (mul8 (.var 23))).eval _ = _
    rw [ev_add, ev_mul8]
    show g 3 + (B.envAt k g d').vars 23 * _ = _
    rw [h23', ofNat_mul8', hg3]
  · rw [ev_mul8, ev_half h23' (by omega), ofNat_mul8']

/-- **`k1` to `k2`**: the next four words sorted into the scratch's word `n + 4`. -/
theorem k1_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k1 (Pq rt σ S m0 k1 (PK1 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k2 (Pq rt σ S m0 k2 (PK2 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, hsf, h16, hp1⟩ := hA.p
  obtain ⟨e22, -, escr, -⟩ := sf_evals (B := k1) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine sort4_kstep hS h4 hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsK1 hpc rfl okK1K2
    (o := 4) (j := xs.length + 4) (by omega) (by omega) ?_ ?_ fun d2 hsf2 hp2 carry =>
      ⟨⟨hsf2, h16, carry _ _ (by rw [length_keySort_W _ _ (by omega)]; decide)
        (by rw [length_keySort_W _ _ (by omega)]; omega)
        (.inr (by rw [length_keySort_W _ _ (by omega)])) hp1⟩, hp2⟩
  · rw [ev_add, e22]; rfl
  · rw [ev_add, escr, show 8 * (xs.length + 4) = 8 * xs.length + 32 by ring, BitVec.ofNat_add]
    show BitVec.ofNat 64 32 + _ = _
    ring

/-- **`k2` to `k3`**: the merge of the two runs into the scratch's word `0`. -/
theorem k2_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k2 (Pq rt σ S m0 k2 (PK2 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k3 (Pq rt σ S m0 k3 (PK3 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, ⟨hsf, h16, hp1⟩, hp2⟩ := hA.p
  obtain ⟨-, e3, escr, -⟩ := sf_evals (B := k2) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  obtain ⟨-, -, -, hlt, hnd, -⟩ := pre_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine merge_kstep hS hmg hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsK2 hpc rfl okK2K3
    (a := xs.length) (b := 0) (length_keySort_W _ _ (by omega)) (length_keySort_W _ _ (by omega))
    (by omega) (by omega) (by omega) hp1 hp2 (keySort_sorted _ _) (keySort_sorted _ _)
    (nodup_windows hnd 0 4 4) (fun x hx => hlt x (by
      rcases List.mem_append.mp hx with h | h <;> exact mem_of_keySort_W h)) escr
    (by rw [e3]; simp) fun d2 hsf2 hp3 _ => ⟨hsf2, h16, ?_⟩
  rw [merge_windows sizes xs 0 4 4] at hp3
  exact hp3

/-- **`k3` to `k4`**: the second half's first four words sorted into the scratch's word
`n + 8`. -/
theorem k3_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k3 (Pq rt σ S m0 k3 (PK3 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k4 (Pq rt σ S m0 k4 (PK4 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, hsf, h16, hp0⟩ := hA.p
  obtain ⟨e22, -, escr, ehalf⟩ := sf_evals (B := k3) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK3 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine sort4_kstep hS h4 hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsK3 hpc rfl okK3K4
    (o := xs.length / 2) (j := xs.length + 8) (by omega) (by omega) ?_ ?_ fun d2 hsf2 hp2 carry =>
      ⟨⟨hsf2, h16, carry _ _ (by rw [length_keySort_W _ _ (by omega)]; decide)
        (by rw [length_keySort_W _ _ (by omega)]; omega)
        (.inr (by rw [length_keySort_W _ _ (by omega)]; omega)) hp0⟩, hp2⟩
  · show (add64 (.var 22) (mul8 half)).eval _ = _
    rw [ev_add, e22, ehalf]
  · show (add64 scrN (.lit 64)).eval _ = _
    rw [ev_add, escr, show 8 * (xs.length + 8) = 8 * xs.length + 64 by ring, BitVec.ofNat_add]
    show _ + BitVec.ofNat 64 64 = _
    ring

/-- **`k4` to `k5`**: the second half's next four words sorted into the scratch's word
`n + 12`. -/
theorem k4_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k4 (Pq rt σ S m0 k4 (PK4 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k5 (Pq rt σ S m0 k5 (PK5 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, ⟨hsf, h16, hp0⟩, hp8⟩ := hA.p
  obtain ⟨e22, -, escr, ehalf⟩ := sf_evals (B := k4) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK4 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine sort4_kstep hS h4 hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsK4 hpc rfl okK4K5
    (o := xs.length / 2 + 4) (j := xs.length + 12) (by omega) (by omega) ?_ ?_
    fun d2 hsf2 hp2 carry =>
      ⟨⟨⟨hsf2, h16, carry _ _ (by rw [length_keySort_W _ _ (by omega)]; decide)
        (by rw [length_keySort_W _ _ (by omega)]; omega)
        (.inr (by rw [length_keySort_W _ _ (by omega)]; omega)) hp0⟩,
        carry _ _ (by rw [length_keySort_W _ _ (by omega)]; decide)
          (by rw [length_keySort_W _ _ (by omega)]; omega)
          (.inr (by rw [length_keySort_W _ _ (by omega)])) hp8⟩, hp2⟩
  · show (add64 (.var 22) (add64 (mul8 half) (.lit 32))).eval _ = _
    rw [ev_add, ev_add, e22, ehalf, show 8 * (xs.length / 2 + 4) = 8 * (xs.length / 2) + 32 by ring,
      BitVec.ofNat_add]
    rfl
  · show (add64 (.lit 96) scrN).eval _ = _
    rw [ev_add, escr, show 8 * (xs.length + 12) = 8 * xs.length + 96 by ring, BitVec.ofNat_add]
    show BitVec.ofNat 64 96 + _ = _
    ring

/-- **`k5` to `k6`**: the merge of the second half's two runs into the scratch's word `n / 2`. -/
theorem k5_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k5 (Pq rt σ S m0 k5 (PK5 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k6 (Pq rt σ S m0 k6 (PK6 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, ⟨⟨hsf, h16, hp0⟩, hp8⟩, hp12⟩ := hA.p
  obtain ⟨-, e3, escr, ehalf⟩ := sf_evals (B := k5) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  obtain ⟨-, -, -, hlt, hnd, -⟩ := pre_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK5 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine merge_kstep hS hmg hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsK5 hpc rfl okK5K6
    (a := xs.length + 8) (b := xs.length / 2) (length_keySort_W _ _ (by omega))
    (length_keySort_W _ _ (by omega)) (by omega) (by omega) (by omega) hp8 hp12
    (keySort_sorted _ _) (keySort_sorted _ _) (nodup_windows hnd _ 4 4) (fun x hx => hlt x (by
      rcases List.mem_append.mp hx with h | h <;> exact mem_of_keySort_W h)) ?_ ?_
    fun d2 hsf2 hp3 carry => ⟨⟨hsf2, by omega, carry _ _
      (by rw [length_keySort_W _ _ (by omega)]; decide)
      (by rw [length_keySort_W _ _ (by omega)]; omega)
      (.inr (by rw [length_keySort_W _ _ (by omega)]; omega)) hp0, ?_⟩, h16⟩
  · show (add64 scrN (.lit 64)).eval _ = _
    rw [ev_add, escr, show 8 * (xs.length + 8) = 8 * xs.length + 64 by ring, BitVec.ofNat_add]
    show _ + BitVec.ofNat 64 64 = _
    ring
  · show (add64 (.var 3) (mul8 half)).eval _ = _
    rw [ev_add, e3, ehalf]
  · rw [merge_windows sizes xs _ 4 4] at hp3
    exact hp3

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
