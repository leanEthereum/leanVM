module

public import ProverX64V3Clmul.Ntt.Transform.ValGaWin
public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverAsm.Runtime.Drain

/-!
# A gathered pass's job: its claims are race-free

`GatheredRunSpec` states a claim's effect as `gatheredEff`: the window read as the model's buffer and written back
whole (`writeWin`). Written back whole, a claim also writes the rows of the other claims, so the pool's race-free
contract does not apply to it as it is. Where the window is mapped, `writeWin` writes the bytes it reads back
unchanged, so on such memory (the job's invariant holds it) a claim is `gaEff`: the bytes of its own tasks' rows
written, the others left (`gatheredEff_eq`). `ga_keepsLive` gives the job's contract for `gaEff`.

A gathered pass's layers read, at a row and a lane, only that lane of the rows of the row's task
(`gaG_readsOwnL`). So a claim of `gaEff` writes only its tasks' rows (`gaWr`), from those rows only, and two
concurrent claims commute (`ga_race`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Statement ProverX64V3Clmul.DispKit

@[expose] public section

/-! ## Bytes written where a test holds -/

/-- The bytes `f b` written to the addresses `a + b`, `b < n`, for which `sel b` holds; the others left. -/
def writeSel (d : DataMem) (a : BitVec 64) (f : Nat → UInt8) (sel : Nat → Bool) : Nat → DataMem
  | 0 => d
  | n + 1 => if sel n then (writeSel d a f sel n).insert (a + BitVec.ofNat 64 n) (f n) else writeSel d a f sel n

/-- **A read of selected written bytes.** -/
theorem get?_writeSel (d : DataMem) (a p : BitVec 64) (f : Nat → UInt8) (sel : Nat → Bool) :
    ∀ n, n ≤ 2 ^ 64 → (writeSel d a f sel n).get? p =
      if (p - a).toNat < n ∧ sel (p - a).toNat = true then some (f (p - a).toNat) else d.get? p
  | 0, _ => by simp [writeSel]
  | n + 1, hn => by
    have ih := get?_writeSel d a p f sel n (by omega)
    simp only [writeSel]
    by_cases hs : sel n = true
    · rw [ite_eq_left hs, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
        ← Std.ExtHashMap.get?_eq_getElem?, ih]
      by_cases h : (p - a).toNat = n
      · have : (a + BitVec.ofNat 64 n == p) = true := by
          simp only [beq_iff_eq]; bv_omega
        rw [ite_eq_left this, ite_eq_left ⟨by omega, h ▸ hs⟩, h]
      · have : ¬ (a + BitVec.ofNat 64 n == p) = true := by
          simp only [beq_iff_eq]; bv_omega
        rw [ite_eq_right this]
        by_cases h' : (p - a).toNat < n ∧ sel (p - a).toNat = true
        · rw [ite_eq_left h', ite_eq_left ⟨by omega, h'.2⟩]
        · rw [ite_eq_right h', ite_eq_right fun h'' ↦ h' ⟨by omega, h''.2⟩]
    · rw [ite_eq_right hs, ih]
      by_cases h' : (p - a).toNat < n ∧ sel (p - a).toNat = true
      · rw [ite_eq_left h', ite_eq_left ⟨by omega, h'.2⟩]
      · rw [ite_eq_right h', ite_eq_right fun h'' ↦ h' ⟨?_, h''.2⟩]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h''.1 with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ h''.2) hs

/-! ## Layers read their key's rows, lane by lane -/

/-- `G` at a row and a lane reads only that lane of the rows with the row's key. -/
def ReadsKeyL {κ : Type} (key : Nat → κ) (G : Buf → Buf) : Prop :=
  ∀ f f' p l, (∀ q, key q = key p → f q l = f' q l) → G f p l = G f' p l

/-- `G` at a row a task owns and a lane reads only that lane of the task's rows. -/
def ReadsOwnL (own : Nat → Option Nat) (G : Buf → Buf) : Prop :=
  ∀ f f' p l, own p ≠ none → (∀ q, own q = own p → f q l = f' q l) → G f p l = G f' p l

theorem layerPass_readsKeyL {κ : Type} {key : Nat → κ} (tw : Nat → K) {logD L : Nat}
    (hk : Partner key logD L) : ReadsKeyL key (layerPass tw logD L) := by
  intro f f' p l h
  have e0 := h _ (hk p).1
  have e1 := h _ (hk p).2
  unfold bflyTop at e0 e1
  simp only [layerPass, e0, e1]

theorem layers_readsKeyL {κ : Type} (key : Nat → κ) (tw : Nat → Nat → K) (logD : Nat) :
    ∀ (count first : Nat), (∀ L, first ≤ L → L < first + count → Partner key logD L) →
      ReadsKeyL key (layers tw logD first count)
  | 0, _, _ => fun _ _ p _ h ↦ h p rfl
  | count + 1, first, h => fun f f' p l hf ↦
    layers_readsKeyL key tw logD count (first + 1) (fun L h1 h2 ↦ h L (by omega) (by omega)) _ _ p l
      fun q hq ↦ layerPass_readsKeyL (tw first) (h first (Nat.le_refl _) (by omega)) f f' q l
        fun q' hq' ↦ hf q' (hq'.trans hq)

/-- Lane by lane reads give row by row reads. -/
theorem ReadsOwnL.reads {own : Nat → Option Nat} {G : Buf → Buf} (h : ReadsOwnL own G) :
    ProverAsm.Runtime.Reads own G := fun v v' p hp hv ↦
  funext fun l ↦ h v v' p l hp fun q hq ↦ congrFun (hv q (.inl hq)) l

section
variable (gp : Gathered) (src : Source) (batch : Nat)

/-- The row of the window's first block at a row's offset in its block is in the row's task. -/
theorem gatheredOwnOf_inPlace (hb : gp.logStep ≤ gp.D - gp.layer) (hok : gp.Ok) {q : Nat}
    (hq : gatheredOwnOf gp batch q ≠ none) :
    gatheredOwnOf gp batch (gp.firstRow + q % gp.B) = gatheredOwnOf gp batch q := by
  have hB : 0 < 2 ^ (gp.D - gp.layer) := Nat.two_pow_pos _
  have hf : gp.firstBlock * 2 ^ (gp.D - gp.layer) = gp.firstRow := Nat.div_mul_cancel hok.first
  have hq1 : (gp.firstBlock * 2 ^ (gp.D - gp.layer) + q % 2 ^ (gp.D - gp.layer)) / 2 ^ (gp.D - gp.layer) =
      gp.firstBlock := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), Nat.zero_add]
  have hd : 2 ^ gp.logStep ∣ 2 ^ (gp.D - gp.layer) := Nat.pow_dvd_pow 2 hb
  have hr : (gp.firstBlock * 2 ^ (gp.D - gp.layer) + q % 2 ^ (gp.D - gp.layer)) % 2 ^ gp.logStep =
      q % 2 ^ gp.logStep := by
    rw [← Nat.mod_mod_of_dvd _ hd, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod,
      Nat.mod_mod_of_dvd _ hd]
  unfold gatheredOwnOf gatheredOwn at hq ⊢
  simp only [show gp.B = 2 ^ (gp.D - gp.layer) from rfl] at hq ⊢
  rw [← hf, hq1, hr]
  by_cases hw : gp.firstBlock ≤ q / 2 ^ (gp.D - gp.layer) ∧
      q / 2 ^ (gp.D - gp.layer) < gp.firstBlock + gp.held / 2 ^ (gp.D - gp.layer)
  · have hw' : gp.firstBlock ≤ gp.firstBlock ∧
        gp.firstBlock < gp.firstBlock + gp.held / 2 ^ (gp.D - gp.layer) := ⟨Nat.le_refl _, by omega⟩
    rw [ite_eq_left hw, ite_eq_left hw']
  · exact absurd (ite_eq_right hw) hq

/-- **A gathered pass's layers read, at a row and a lane, only that lane of the row's task's rows.** -/
theorem gaG_readsOwnL (hok : gp.Ok) :
    ReadsOwnL (gatheredOwnOf gp batch) (fun f ↦ gatheredG gp src f) := by
  have hg := hok.layer_g
  have hlog : gp.logStep ≤ gp.D - gp.layer := by unfold Gathered.logStep; omega
  -- the layers' key: the block of layer `layer` and the residue modulo `step`
  have hk : ∀ p q, (q / 2 ^ (gp.D - gp.layer), q % 2 ^ (gp.D - gp.layer - gp.g)) =
      (p / 2 ^ (gp.D - gp.layer), p % 2 ^ (gp.D - gp.layer - gp.g)) →
      gatheredOwnOf gp batch q = gatheredOwnOf gp batch p := fun p q h ↦ by
    unfold gatheredOwnOf gatheredOwn Gathered.logStep
    rw [show q / 2 ^ (gp.D - gp.layer) = p / 2 ^ (gp.D - gp.layer) from congrArg Prod.fst h,
      show q % 2 ^ (gp.D - gp.layer - gp.g) = p % 2 ^ (gp.D - gp.layer - gp.g) from congrArg Prod.snd h]
  intro f f' p l hp h
  refine layers_readsKeyL _ (AdditiveNtt.standard gp.D).twiddle gp.D gp.g gp.layer
    (fun L h1 h2 ↦ (partner_block (L := L) (k := gp.D - gp.layer) (by omega) (by omega)).pair
      (partner_residue (L := L) (s := gp.D - gp.layer - gp.g) (by omega))) _ _ p l
    fun q hq ↦ ?_
  have hqo := hk p q hq
  cases src with
  | replicas => exact h q hqo
  | inPlace =>
    show f (gp.firstRow + q % gp.B) l = f' (gp.firstRow + q % gp.B) l
    exact h _ ((gatheredOwnOf_inPlace gp batch hlog hok (hqo ▸ hp)).trans hqo)
  | rows m => rfl
  | lanes msg n => rfl

/-- `ownEff`'s loop over distinct tasks: each row a listed task owns set to `G`, the others left. -/
theorem foldl_ownEff {own : Nat → Option Nat} {G : Buf → Buf} (hG : ProverAsm.Runtime.Reads own G) :
    ∀ (ts : List Nat), ts.Nodup → ∀ (V : Buf) (p : Nat),
      ts.foldl (fun d i ↦ ownEff own G i d) V p =
        if (own p).any (fun t ↦ decide (t ∈ ts)) then G V p else V p
  | [], _, V, p => by cases own p <;> rfl
  | t :: ts, hnd, V, p => by
    obtain ⟨hnt, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, foldl_ownEff hG ts hnd]
    cases ho : own p with
    | none =>
      show ownEff own G t V p = V p
      unfold ownEff; rw [ho]; rfl
    | some t' =>
      simp only [Option.any_some, List.mem_cons, decide_eq_true_eq]
      by_cases h1 : t' ∈ ts
      · have hne : t' ≠ t := fun e ↦ hnt (e ▸ h1)
        rw [ite_eq_left h1, ite_eq_left (.inr h1)]
        refine hG _ _ p (by rw [ho]; exact Option.some_ne_none _) fun q hq ↦ ?_
        unfold ownEff
        refine ite_eq_right fun hq' ↦ ?_
        rcases hq with hq | hq
        · rw [hq, ho] at hq'; exact hne (Option.some.inj hq')
        · rw [hq] at hq'; cases hq'
      · rw [ite_eq_right h1]
        unfold ownEff
        by_cases h2 : t' = t
        · rw [ho, ite_eq_left (congrArg some h2), ite_eq_left (.inl h2)]
        · rw [ho, ite_eq_right fun e ↦ h2 (Option.some.inj e), ite_eq_right (by tauto)]

/-! ## A claim's bytes -/

/-- The row of the window's byte `b`. -/
abbrev gaRow (b : Nat) : Nat := gp.firstRow + b / 8 / gp.numNtts

/-- The window's bytes. -/
abbrev gaN : Nat := 8 * (gp.held * gp.numNtts)

/-- The claim `cl` takes the window's byte `b`: a task of its own owns the byte's row. -/
def gaSel (cl : Claim) (b : Nat) : Bool :=
  (gatheredOwnOf gp batch (gaRow gp b)).any fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)

/-- The model's buffer a claim leaves, on the window read from `d`. -/
abbrev gaV (w : BitVec 64) (cl : Claim) (d : DataMem) : Buf :=
  loopEff (ownEff (gatheredOwnOf gp batch) fun f p ↦ gatheredG gp src f p) cl
    (winBuf d w gp.numNtts gp.firstRow)

/-- **A gathered pass's claim**, writing only its tasks' rows. -/
def gaEff (w : BitVec 64) (cl : Claim) (d : DataMem) : DataMem :=
  writeSel d w (fun b ↦ ((gaV gp src batch w cl d) (gaRow gp b) (b / 8 % gp.numNtts)).toBytes.getD (b % 8) 0)
    (gaSel gp batch cl) (gaN gp)

/-- **The bytes a claim writes**: its tasks' rows'. -/
def gaWr (w : BitVec 64) (cl : Claim) (p : BitVec 64) : Prop :=
  (p - w).toNat < gaN gp ∧ gaSel gp batch cl (p - w).toNat = true

end

/-! ## A claim reads and writes its tasks' rows -/

section
variable {gp : Gathered} {src : Source} {batch : Nat} {w : BitVec 64}

/-- Byte `i` of word `l` of row `k` of the window, its offset. -/
theorem winByte_div {n k l i : Nat} (hl : l < n) (hi : i < 8) :
    (8 * (k * n + l) + i) / 8 / n = k ∧ (8 * (k * n + l) + i) / 8 % n = l ∧ (8 * (k * n + l) + i) % 8 = i := by
  have e : (8 * (k * n + l) + i) / 8 = k * n + l := by omega
  rw [e]
  refine ⟨?_, ?_, by omega⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- The address of byte `i` of word `l` of row `firstRow + k`. -/
theorem winAddr_add (n firstRow k l i : Nat) :
    winAddr w n firstRow (firstRow + k) l + BitVec.ofNat 64 i = w + BitVec.ofNat 64 (8 * (k * n + l) + i) := by
  unfold winAddr off
  rw [Nat.add_sub_cancel_left, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The window's byte `b` is byte `b % 8` of its word. -/
theorem winAddr_byte (b : Nat) :
    winAddr w gp.numNtts gp.firstRow (gaRow gp b) (b / 8 % gp.numNtts) + BitVec.ofNat 64 (b % 8) =
      w + BitVec.ofNat 64 b := by
  rw [winAddr_add]
  congr 2
  have h1 : gp.numNtts * (b / 8 / gp.numNtts) + b / 8 % gp.numNtts = b / 8 := Nat.div_add_mod _ _
  rw [Nat.mul_comm (b / 8 / gp.numNtts) gp.numNtts]
  omega

theorem sub_ofNat_toNat {b : Nat} (hb : b < 2 ^ 64) : (w + BitVec.ofNat 64 b - w).toNat = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- A row a task owns is in the window. -/
theorem gatheredOwnOf_win (hok : gp.Ok) {q t : Nat} (hq : gatheredOwnOf gp batch q = some t) :
    gp.firstRow ≤ q ∧ q < gp.firstRow + gp.held := by
  unfold gatheredOwnOf gatheredOwn at hq
  by_cases hw : gp.firstBlock ≤ q / 2 ^ (gp.D - gp.layer) ∧
      q / 2 ^ (gp.D - gp.layer) < gp.firstBlock + gp.held / gp.B
  · exact (blockWin (Nat.two_pow_pos _) hok.first hok.held).mp hw
  · rw [ite_eq_right hw] at hq; cases hq

/-- **A byte of a row of one of the claim's tasks is the claim's.** -/
theorem gaWr_word (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) {cl : Claim} {q t l i : Nat}
    (hq : gatheredOwnOf gp batch q = some t) (ht : cl.start ≤ t ∧ t < cl.stop) (hl : l < gp.numNtts)
    (hi : i < 8) : gaWr gp batch w cl (winAddr w gp.numNtts gp.firstRow q l + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := gatheredOwnOf_win hok hq
  obtain ⟨k, rfl⟩ : ∃ k, q = gp.firstRow + k := ⟨q - gp.firstRow, by omega⟩
  have hk : k < gp.held := by omega
  have hrow : (k + 1) * gp.numNtts ≤ gp.held * gp.numNtts := Nat.mul_le_mul_right _ hk
  have hb : 8 * (k * gp.numNtts + l) + i < gaN gp := by
    unfold gaN; rw [Nat.succ_mul] at hrow; omega
  rw [winAddr_add]
  unfold gaWr
  rw [sub_ofNat_toNat (by omega)]
  refine ⟨hb, ?_⟩
  unfold gaSel gaRow
  rw [(winByte_div hl hi).1, hq]
  simp [ht]

variable (src) in
/-- The model's buffer a claim leaves, at a row of one of its tasks: the layers on the window. -/
theorem gaV_own (hok : gp.Ok) {cl : Claim} {d : DataMem} {p t : Nat} (hp : gatheredOwnOf gp batch p = some t)
    (ht : cl.start ≤ t ∧ t < cl.stop) :
    gaV gp src batch w cl d p = gatheredG gp src (winBuf d w gp.numNtts gp.firstRow) p := by
  unfold gaV loopEff
  rw [foldl_ownEff (gaG_readsOwnL gp src batch hok).reads _ List.nodup_range', hp]
  simp only [Option.any_some, List.mem_range'_1, decide_eq_true_eq]
  rw [ite_eq_left ⟨ht.1, by omega⟩]

variable (src) in
/-- The model's buffer a claim leaves, at a row of no task of its own: the window. -/
theorem gaV_not (hok : gp.Ok) {cl : Claim} {d : DataMem} {p : Nat}
    (hp : ¬ (gatheredOwnOf gp batch p).any (fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)) = true) :
    gaV gp src batch w cl d p = winBuf d w gp.numNtts gp.firstRow p := by
  unfold gaV loopEff
  rw [foldl_ownEff (gaG_readsOwnL gp src batch hok).reads _ List.nodup_range']
  refine ite_eq_right fun h ↦ hp ?_
  cases ho : gatheredOwnOf gp batch p with
  | none => rw [ho] at h; cases h
  | some t =>
    rw [ho] at h
    simp only [Option.any_some, List.mem_range'_1, decide_eq_true_eq] at h ⊢
    omega

variable (src) in
/-- **What a claim writes depends only on its bytes.** -/
theorem gaEff_agree (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) {cl : Claim} {d d' : DataMem}
    (h : ∀ p, gaWr gp batch w cl p → d.get? p = d'.get? p) :
    ∀ p, gaWr gp batch w cl p → (gaEff gp src batch w cl d).get? p = (gaEff gp src batch w cl d').get? p := by
  intro p hp
  unfold gaEff
  have hp' : (p - w).toNat < gaN gp ∧ gaSel gp batch cl (p - w).toNat = true := hp
  rw [get?_writeSel _ _ _ _ _ _ hN, get?_writeSel _ _ _ _ _ _ hN, ite_eq_left hp', ite_eq_left hp']
  have hsel := hp.2
  unfold gaSel at hsel
  obtain ⟨t, ho, ht⟩ : ∃ t, gatheredOwnOf gp batch (gaRow gp (p - w).toNat) = some t ∧
      cl.start ≤ t ∧ t < cl.stop := by
    cases ho : gatheredOwnOf gp batch (gaRow gp (p - w).toNat) with
    | none => rw [ho] at hsel; cases hsel
    | some t => rw [ho] at hsel; simp only [Option.any_some, decide_eq_true_eq] at hsel; exact ⟨t, rfl, hsel⟩
  have hn : 0 < gp.numNtts := by
    rcases Nat.eq_zero_or_pos gp.numNtts with h0 | h0
    · have := hp.1; unfold gaN at this; rw [h0, Nat.mul_zero, Nat.mul_zero] at this; omega
    · exact h0
  rw [gaV_own src hok ho ht, gaV_own src hok ho ht]
  congr 3
  refine gaG_readsOwnL gp src batch hok _ _ _ _ (by rw [ho]; exact Option.some_ne_none _) fun q hq ↦ ?_
  unfold winBuf
  congr 2
  exact wordOf_congr fun i hi ↦ h _ (gaWr_word hok hN (hq.trans ho) ht (Nat.mod_lt _ hn) hi)

/-- **A claim writes only its bytes.** -/
theorem gaEff_same (hN : gaN gp ≤ 2 ^ 64) (cl : Claim) (d : DataMem) :
    SameOutside d (gaEff gp src batch w cl d) (gaWr gp batch w cl) := fun p hp ↦ by
  have hp' : ¬ ((p - w).toNat < gaN gp ∧ gaSel gp batch cl (p - w).toNat = true) := hp
  unfold gaEff
  rw [get?_writeSel _ _ _ _ _ _ hN, ite_eq_right hp']

/-- Concurrent claims write apart bytes. -/
theorem gaWr_disj {cl cl' : Claim} (hc : cl.stop ≤ cl'.start ∨ cl'.stop ≤ cl.start) {p : BitVec 64}
    (h : gaWr gp batch w cl p) (h' : gaWr gp batch w cl' p) : False := by
  have hs := h.2
  have hs' := h'.2
  unfold gaSel at hs hs'
  cases ho : gatheredOwnOf gp batch (gaRow gp (p - w).toNat) with
  | none => rw [ho] at hs; cases hs
  | some t =>
    rw [ho] at hs hs'
    simp only [Option.any_some, decide_eq_true_eq] at hs hs'
    omega

/-- **A gathered pass's claims are race-free**: they write their tasks' rows from those rows, apart for
concurrent claims, which commute, and none of the `WORKER_ID` cell's bytes. -/
theorem ga_race (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) {cell : BitVec 64}
    (hwc : ∀ i < 8, ¬ InRange w (gaN gp) (cell + BitVec.ofNat 64 i)) :
    Confined (gaEff gp src batch w) (gaWr gp batch w) (gaWr gp batch w) cell ∧
      RaceFree (gaWr gp batch w) (gaWr gp batch w) (fun _ ↦ False) ∧
      CommuteUpTo Eq (gaEff gp src batch w) := by
  refine ⟨⟨fun cl d ↦ gaEff_same hN cl d,
    fun cl d d' h ↦ gaEff_agree src hok hN fun p hp ↦ h p (.inr hp),
    fun cl i hi ↦ ⟨fun h ↦ hwc i hi h.1, fun h ↦ hwc i hi h.1⟩⟩,
    fun cl cl' hc p hw hr ↦ hr.elim (gaWr_disj hc.2 hw) (gaWr_disj hc.2 hw), fun cl cl' hc d ↦ ?_⟩
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  by_cases h1 : gaWr gp batch w cl p
  · have h2 : ¬ gaWr gp batch w cl' p := gaWr_disj hc.2 h1
    rw [gaEff_same hN cl' _ p h2]
    refine gaEff_agree src hok hN (fun q hq ↦ ?_) p h1
    exact (gaEff_same hN cl' d q fun h' ↦ gaWr_disj hc.2 hq h').symm
  · rw [gaEff_same hN cl _ p h1]
    by_cases h2 : gaWr gp batch w cl' p
    · refine gaEff_agree src hok hN (fun q hq ↦ ?_) p h2
      exact gaEff_same hN cl d q fun h' ↦ gaWr_disj hc.2 h' hq
    · rw [gaEff_same hN cl' _ p h2, gaEff_same hN cl d p h1, gaEff_same hN cl' d p h2]

/-- **A gathered pass's claims respect `CellSame`**: equal but on worker `0`'s `SCRATCH` cell, the window's words
apart from the cell. -/
theorem ga_upTo (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) {tb : BitVec 64} {off : Nat}
    (hwcell : ∀ p, InRange w (gaN gp) p → ¬ ScratchCellByte tb off p) :
    UpToBlocks (gaEff gp src batch w) (CellSame tb off) (fun _ _ ↦ False) (ScratchCellByte tb off) where
  refl _ _ _ := rfl
  symm _ _ h p hp := (h p hp).symm
  trans _ _ _ h1 h2 p hp := (h2 p hp).trans (h1 p hp)
  congr cl d d' h p hp := by
    by_cases hw : gaWr gp batch w cl p
    · exact (gaEff_agree src hok hN (fun q hq ↦ (h q (hwcell q hq.1)).symm) p hw).symm
    · rw [gaEff_same hN cl d' p hw, gaEff_same hN cl d p hw]
      exact h p hp
  agree _ _ h p _ _ hp := (h p hp).symm

/-! ## The contract's claims are these, where the window is mapped -/

variable (src) in
/-- **`gatheredEff` is `gaEff` on memory that maps the window**: `writeWin` writes the bytes of the rows no task of
the claim owns as it reads them. -/
theorem gatheredEff_eq (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) {d : DataMem}
    (hm : Mapped d w (gaN gp)) (cl : Claim) :
    gatheredEff gp src batch w cl d = gaEff gp src batch w cl d := by
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold gatheredEff writeWin gaEff
  rw [get?_writeBytes _ _ _ _ _ hN, get?_writeSel _ _ _ _ _ _ hN]
  by_cases hb : (p - w).toNat < gaN gp
  · rw [ite_eq_left hb]
    by_cases hs : gaSel gp batch cl (p - w).toNat = true
    · rw [ite_eq_left ⟨hb, hs⟩]
    · rw [ite_eq_right fun h ↦ hs h.2]
      have hsel : ¬ (gatheredOwnOf gp batch (gaRow gp (p - w).toNat)).any
          (fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)) = true := hs
      rw [show loopEff (ownEff (gatheredOwnOf gp batch) fun f p ↦ gatheredG gp src f p) cl
          (winBuf d w gp.numNtts gp.firstRow) = gaV gp src batch w cl d from rfl, gaV_not src hok hsel]
      set b := (p - w).toNat
      have hpe : p = w + BitVec.ofNat 64 b := ProverAsm.Runtime.eq_add_off.symm
      have hw8 : Mapped d (winAddr w gp.numNtts gp.firstRow (gaRow gp b) (b / 8 % gp.numNtts)) 8 := by
        intro i hi
        have hr : b / 8 * 8 + i < gaN gp := by unfold gaN at hb ⊢; omega
        have := hm _ hr
        rw [← winAddr_byte (w := w) (b / 8 * 8 + i)] at this
        have e1 : (b / 8 * 8 + i) / 8 = b / 8 := by omega
        have e2 : (b / 8 * 8 + i) % 8 = i := by omega
        unfold gaRow at this ⊢
        rwa [e1, e2] at this
      rw [hpe, ← winAddr_byte (w := w) b,
        HandOver.byte_of_wordOf hw8 (Nat.mod_lt _ (by decide)), List.getD_eq_getElem?_getD]
      unfold winBuf
      rw [List.getElem?_eq_getElem (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
      rfl
  · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb h.1]

end

/-! ## The job's invariant reads its regions but the window -/

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Agree.of_region {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) : Agree d d' a n :=
  fun _ hi ↦ h _ (ProverAsm.Commit.X64.inRange_add _ hi)

theorem Agree.sub {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {o m : Nat}
    (hom : o + m ≤ n) : Agree d d' (off a o) m := fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem Agree.bytesAt {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (ha : Agree d d' a bs.length) : BytesAt d' a bs := fun i hi ↦ (ha i hi).trans (h i hi)

theorem Agree.usizeAt {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) (ha : Agree d d' a 8) :
    UsizeAt d' a n :=
  ⟨h.1, Agree.bytesAt h.2 fun i hi ↦ ha i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)⟩

theorem Agree.ksAt {d d' : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs)
    (ha : Agree d d' a (8 * xs.length)) : KsAt d' a xs :=
  ⟨h.1, Agree.bytesAt h.2 fun i hi ↦ ha i (by
    rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes] at hi)⟩

theorem Agree.vecAt {d d' : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) (ha : Agree d d' a 24) :
    VecAt d' a p n := by
  obtain ⟨cap, h0, h8, h16, r⟩ := h
  exact ⟨cap, Agree.usizeAt h0 fun i hi ↦ ha i (by omega), (ha.sub (o := 8) (m := 8) (by omega)).usizeAt h8,
    (ha.sub (o := 16) (m := 8) (by omega)).usizeAt h16, r⟩

section
variable [Kraken.Labels]

/-- The batch of a gathered pass's task: `8` residues for a lane-major message, else `1`. -/
abbrev gaBatch (src : GSrc) : Nat := if src.staged then 8 else 1

/-- A gathered pass's job. -/
abbrev gaJob (gp : Gathered) (src : GSrc) (env : BitVec 64) : Job :=
  ⟨env, addrOf gatheredRunVtableLabel, gp.step / gaBatch src, vtEntry gatheredRunVtableLabel⟩

/-- The message's region of a lane-major source. -/
abbrev gaMsgR (src : GSrc) : List (BitVec 64 × Nat) :=
  match src with | .lanes m len _ => [(m, 8 * len)] | _ => []

/-- The regions the job's invariant reads: all of the job's but the window's words. -/
abbrev gaInvR (gp : Gathered) (src : GSrc) (env pass win ntt basep ev tb : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(env, 32), (pass, 193), (win, windowHdrBytes), (basep, 8)] ++ nttRegions ntt ev tb gp.D ++
    tableRegions transformTables ++ tlsIndexRegions [addrOf scratchTlsIndexLabel] ++ gaMsgR src

/-- **A gathered pass's job's invariant** (`GatheredRunSpec`'s). -/
def GaInv (gp : Gathered) (src : GSrc) (stream : Bool) (msg : Array K) (env pass win ntt basep w ev tb : BitVec 64)
    (d : DataMem) : Prop :=
  GEnvAt d env pass win ntt basep w gp src stream ∧ NttAt d ntt ev tb gp.D ∧
    (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧ TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
    (match src with | .lanes m len _ => KsAt d m msg.toList ∧ msg.size = len | _ => True)

variable {gp : Gathered} {src : GSrc} {stream : Bool} {msg : Array K}
  {env pass win ntt basep w ev tb : BitVec 64}

/-- **The invariant reads only its regions**, and the window's words mapped. -/
theorem GaInv.congr {d d' : DataMem} (h : GaInv gp src stream msg env pass win ntt basep w ev tb d)
    (hag : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → d'.get? p = d.get? p)
    (hk : ∀ i < gaN gp, (d.get? (w + BitVec.ofNat 64 i)).isSome → (d'.get? (w + BitVec.ofNat 64 i)).isSome) : GaInv gp src stream msg env pass win ntt basep w ev tb d' := by
  have R : ∀ r ∈ gaInvR gp src env pass win ntt basep ev tb, Agree d d' r.1 r.2 :=
    fun r hr ↦ Agree.of_region fun p hp ↦ hag p ⟨r, hr, hp⟩
  have aE := R (env, 32) (by simp [gaInvR])
  have aP := R (pass, 193) (by simp [gaInvR])
  have aW := R (win, windowHdrBytes) (by simp [gaInvR])
  have aB := R (basep, 8) (by simp [gaInvR])
  have aN := R (ntt, nttBytes) (by simp [gaInvR, nttRegions])
  have aV := R (ev, 8 * (nttEvals gp.D).length) (by simp [gaInvR, nttRegions])
  have aT := R (tb, tableBytes * gp.D) (by simp [gaInvR, nttRegions])
  have mT : ∀ t ∈ transformTables, (addrOf t.1, t.2.length) ∈ gaInvR gp src env pass win ntt basep ev tb :=
    fun t ht ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have aI := R (addrOf scratchTlsIndexLabel, 16) (by simp [gaInvR, tlsIndexRegions])
  obtain ⟨⟨e0, e8, e16, e24, eb, hws, hs, ⟨w0, w8, w16, w24, w32, wnw, wal, wm⟩⟩,
    ⟨⟨hv, hk1⟩, hv2, hk2⟩, htab, htls, hmsg⟩ := h
  refine ⟨⟨(aE.sub (o := 0) (m := 8) (by omega)).usizeAt (by rwa [show off env 0 = env from BitVec.add_zero _]) |>
      fun h ↦ by rwa [show off env 0 = env from BitVec.add_zero _] at h,
    (aE.sub (by omega)).usizeAt e8, (aE.sub (by omega)).usizeAt e16, (aE.sub (by omega)).usizeAt e24,
    (Agree.usizeAt eb fun i hi ↦ aB i hi), fun x hx ↦ (aP.sub (by have := gpassWords_off gp src stream x hx; omega)).usizeAt (hws x hx),
    (aP.sub (o := 192) (m := 1) (by omega)).bytesAt hs,
    ⟨Agree.usizeAt w0 fun i hi ↦ aW i (by unfold windowHdrBytes; omega),
      (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w8,
      (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w16, (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w24,
      fun i hi ↦ by rw [(aW.sub (o := 32) (m := windowHdrBytes - 32) (by unfold windowHdrBytes; omega)) i hi]
                    exact w32 i hi,
      wnw, wal, fun i hi ↦ hk i hi (wm i hi)⟩⟩,
    ⟨⟨Agree.vecAt hv fun i hi ↦ aN i (by unfold nttBytes; omega), Agree.ksAt hk1 aV⟩,
      Agree.vecAt hv2 (aN.sub (by unfold nttBytes; omega)), Agree.ksAt hk2 fun i hi ↦ aT i (by
        rwa [length_nttTables', ← Nat.mul_assoc] at hi)⟩,
    fun t ht ↦ Agree.bytesAt (htab t ht) (R _ (mT t ht)),
    ⟨fun i hi ↦ by rw [aI i hi]; exact htls.1 i hi, htls.2.1,
      ProverAsm.Runtime.WordAt.of_agree htls.2.2 fun i hi ↦ (aI.sub (o := 8) (m := 8) (by omega)) i hi⟩, ?_⟩
  cases src with
  | lanes m len nL => exact ⟨Agree.ksAt hmsg.1 fun i hi ↦ R (m, 8 * len) (by simp [gaInvR]) i (by
      rw [← hmsg.2]; simpa using hi), hmsg.2⟩
  | _ => trivial

/-- The job's regions (`GatheredRunSpec`'s). -/
abbrev gaJobRs (gp : Gathered) (src : GSrc) (env pass win ntt basep w ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(env, 32), (pass, 193), (win, windowHdrBytes), (basep, 8), winRegion w gp.numNtts gp.held] ++
    nttRegions ntt ev tb gp.D ++ tableRegions transformTables ++ tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
    gaMsgR src

/-- **The job's invariant survives the claims' writes**, its regions apart from the window's words. -/
theorem ga_invFrame {batch : Nat}
    (hap : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → ¬ InRange w (gaN gp) p) :
    InvFrame (GaInv gp src stream msg env pass win ntt basep w ev tb) (gaWr gp batch w) :=
  fun _ _ h hk hs ↦ h.congr (fun p hp ↦ hs p fun ⟨_, hw⟩ ↦ hap p hp hw.1) fun _ _ hm ↦ hk _ hm

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}
  {gp : Gathered} {src : GSrc} {stream : Bool} {msg : Array K} {env pass win ntt basep w ev tb : BitVec 64}

/-- **A gathered pass's job keeps the live blocks**, its claims `gaEff`: `GatheredRunSpec`'s, the window mapped
where its invariant holds. -/
theorem ga_keepsLive (hs : GatheredRunSpec rt S cell tbs off) (hok : gp.Ok) (hn0 : 0 < gp.numNtts)
    (hsg : src.staged → 8 ∣ gp.numNtts ∧ 3 ≤ gp.logStep) (hstep : gp.step * gp.numNtts < 2 ^ 64)
    (hal : stream = true → 64 ∣ w.toNat) (hN : gaN gp ≤ 2 ^ 64) (hdt : ScratchDtpoff off)
    (hcxa : CxaThreadAtexitLinked) :
    KeepsLiveJob rt S T tbs off (gaJob gp src env) cell (GaInv gp src stream msg env pass win ntt basep w ev tb)
      (fun p ↦ InRegions (gaJobRs gp src env pass win ntt basep w ev tb) p) (fun _ _ ↦ True)
      (gaEff gp (src.model msg) (gaBatch src) w) (CellSame (tbs 0) off) (fun _ ↦ []) := by
  intro cl hcl σ lines m hm
  have hmap : Mapped m.dmem w (gaN gp) := hm.1.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine (hs T gp src stream msg env pass win ntt basep w ev tb hok hn0 hsg hstep hal hdt hcxa cl hcl σ lines m
    hm).mono
    fun st hpo ↦ hpo.imp_left fun hq ↦ ?_
  obtain ⟨hpc, hsp, σ', l', ⟨⟨d, hd, hso⟩, hsv, hdf⟩, hst, hjh, hlive⟩ := hq
  exact ⟨hpc, hsp, σ', l', ⟨⟨d, by rw [← gatheredEff_eq _ hok hN hmap cl]; exact hd, hso⟩, hsv, hdf⟩, hst, hjh,
    hlive⟩

/-- **`drain`'s contract at a gathered pass's site**, from the pool's for race-free jobs and `GatheredRunSpec`, the
output's bytes the window's words and worker `0`'s `SCRATCH` cell, for the job's regions but the window apart from
them, the window and the invariant's regions off the cell, and a `WORKER_ID` cell off the window. -/
theorem ga_drain {w0 : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hd : DrainSpecRaceFree rt S cell off) (hs : GatheredRunSpec rt S cell tbs off) (hok : gp.Ok)
    (hn0 : 0 < gp.numNtts) (hsg : src.staged → 8 ∣ gp.numNtts ∧ 3 ≤ gp.logStep)
    (hstep : gp.step * gp.numNtts < 2 ^ 64) (hal : stream = true → 64 ∣ w.toNat) (hN : gaN gp ≤ 2 ^ 64)
    (hdt : ScratchDtpoff off) (hcxa : CxaThreadAtexitLinked)
    (hap : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → ¬ InRange w (gaN gp) p)
    (hwc : ∀ i < 8, ¬ InRange w (gaN gp) (cell + BitVec.ofNat 64 i))
    (hwcell : ∀ p, InRange w (gaN gp) p → ¬ ScratchCellByte (tbs 0) off p)
    (hicell : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → ¬ ScratchCellByte (tbs 0) off p) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (gaJob gp src env) cell 0 w0 m ∧
        DrainIn rt S T tbs off (gaJob gp src env) (GaInv gp src stream msg env pass win ntt basep w ev tb)
          (fun p ↦ InRegions (gaJobRs gp src env pass win ntt basep w ev tb) p) (fun _ _ ↦ True) (fun _ ↦ [])
          (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) σ lines m)
      (fun m m' ↦ DispPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) rt σ T tbs off lines
        (JobVal T (gaJob gp src env).tasks (gaEff gp (src.model msg) (gaBatch src) w) (CellSame (tbs 0) off)
          (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) (fun _ ↦ False) tbs off (fun _ ↦ [])
          (KeepsLiveJob rt S T tbs off (gaJob gp src env) cell (GaInv gp src stream msg env pass win ntt basep w ev tb)
            (fun p ↦ InRegions (gaJobRs gp src env pass win ntt basep w ev tb) p) (fun _ _ ↦ True)
            (gaEff gp (src.model msg) (gaBatch src) w) (CellSame (tbs 0) off) (fun _ ↦ [])))
        m m') := by
  have hkl := ga_keepsLive (T := T) (env := env) (pass := pass) (win := win) (ntt := ntt) (basep := basep) (ev := ev)
    (tb := tb) (msg := msg) hs hok hn0 hsg hstep hal hN hdt hcxa
  obtain ⟨hcf, hrace, hcom⟩ := ga_race (src := src.model msg) (batch := gaBatch src) hok hN hwc
  exact kit_drain hd (ga_upTo hok hN hwcell)
    (fun cl hcl σ lines m hm ↦ (hkl cl hcl σ lines m hm).mono fun _ h ↦
      h.imp_left fun ⟨h1, h2, σ', l', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', l', h3, h4, h5⟩)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hcf (ga_invFrame hap) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ hsm hi ↦ hi.congr (fun p hp ↦ hsm p (hicell p hp)) fun i hi' hm ↦ by
      rw [hsm _ (hwcell _ (ProverAsm.Commit.X64.inRange_add _ hi'))]; exact hm)
    (fun _ _ _ _ _ ↦ trivial) (freeFrame_none _ _ _) hrace (fun _ h ↦ h.elim)
    (fun cl cl' hc d _ _ ↦ by rw [hcom cl cl' hc d])
    fun q hq ↦ ⟨fun _ hw ↦ hq (.inl hw.1), id, fun _ h ↦ h, fun h ↦ hq (.inr h)⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
