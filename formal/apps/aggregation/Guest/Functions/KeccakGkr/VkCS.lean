/-
  Guest.Functions.KeccakGkr.VkCS

  `verify_keccak`'s callees' words, on the layout.
-/

module

public import Guest.Functions.KeccakGkr.VkCM
public import Guest.Functions.KeccakGkr.VkCS1
import Guest.Functions.KeccakGkr.VkCK
import Guest.Functions.KeccakGkr.VkSpec
import Guest.Functions.KeccakGkr.LayerCG
import Guest.Functions.KeccakGkr.PackChain

/-!
# The callees' words

`kids_lins`: on the layout (`Ctx`), the memory holds each callee's words, and they lie in the caller's words, the frame runs, the buffers or the earlier callees' returned layouts (`RegionsOk`).

Each callee's words are slices (`InL`) of the caller's words, the frame runs, the buffers
(`D.src`) or an earlier callee's results: layer `k` reads the run the layer before returns (the
first, the segment's frame run), its next record in the claims' buffer, its words at the cursor
(`xs_layer`), its claim's layout (the first claim's in the buffers and the caller's words, a later
one's in the layer before's buffers) and the window tables; the plain rounds and the opening's
loop read the frame run of `gamma`'s state, the runs the callee before returns, the rounds' words
(`xs_ms`), the point (`point_eq`) and the opening's records (`own0_eq`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common

@[expose] public section

/-! ## Lists -/

theorem flatMap_length_const {α β : Type} {f : α → List β} {c : ℕ} :
    ∀ {l : List α}, (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
      flatMap_length_const fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons]
    ring

theorem flatMap_range_split {α : Type} (f : ℕ → List α) {k : ℕ} :
    ∀ {n : ℕ}, k < n → ∃ post, (List.range n).flatMap f = (List.range k).flatMap f ++ f k ++ post
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · obtain ⟨post, hp⟩ := flatMap_range_split f h
      exact ⟨post ++ f n, by rw [List.range_succ, List.flatMap_append, hp]; simp⟩
    · exact ⟨[], by rw [List.range_succ, List.flatMap_append]; simp⟩

theorem take_succ_eq {α : Type} {l : List α} {k : ℕ} (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl

theorem cs_getD_take_lt {α : Type} {l : List α} {j n : ℕ} {d : α} (hj : j < n) (hl : j < l.length) :
    (l.take n).getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, hj, hl]

theorem getElem_mem_take {α : Type} {l : List α} {j i : ℕ} (hj : j < i) (hl : j < l.length) :
    l[j] ∈ l.take i :=
  List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_take]; omega, by simp⟩

theorem getD_eq_get {α : Type} {l : List α} {j : ℕ} {d : α} (hl : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD, hl]

theorem fs_eta (s : Fs) (h : s.pend = []) : (⟨s.state, []⟩ : Fs) = s := by
  cases s; simp_all

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-! ## The words read -/

theorem ltXs_length (h : D.Ok) : ∀ T ∈ D.Ts, (ltXs T).length = 84 + 2 * D.ny := by
  intro T hT
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hT
  have hj' : j < 12 := by rw [ok_Ts h] at hj; exact hj
  have hok := D.layer_ok h hj'
  have e : ltXs D.Ts[j] = (D.layer j).xs := by
    show _ = ltXs (D.T j)
    rw [T, getD_eq_get (by omega)]
  rw [e, LayerData.xs_length hok.product_len hok.pack_len hok.local_len, D.layer_y h hj'.le]
  simp only [ny]
  omega

theorem pre_length (h : D.Ok) {k : ℕ} (hk : k ≤ 12) :
    ([D.committed] ++ (D.Ts.take k).flatMap ltXs).length = D.lcur k := by
  rw [List.length_append, flatMap_length_const fun T hT ↦ ltXs_length h T (List.mem_of_mem_take hT),
    List.length_take, ok_Ts h, Nat.min_eq_left hk]
  simp only [List.length_singleton, lcur]

/-- Layer `k`'s words at the cursor. -/
theorem xs_layer (h : D.Ok) {k : ℕ} (hk : k < 12) :
    D.xs = ([D.committed] ++ (D.Ts.take k).flatMap ltXs) ++ (D.layer k).xs ++
      ((D.Ts.drop (k + 1)).flatMap ltXs ++ D.ms.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices) := by
  have hk' : k < D.Ts.length := by rw [ok_Ts h]; exact hk
  have e : (D.layer k).xs = ltXs D.Ts[k] := by
    show ltXs (D.T k) = _
    rw [T, getD_eq_get (by omega)]
  rw [e, xs]
  conv_lhs => rw [← List.take_append_drop k D.Ts, List.drop_eq_getElem_cons hk']
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem ms_split : D.ms = D.ms4 ++ D.rounds ++ D.ms6 := by
  have e : D.ms6 = (D.ms.drop 4).drop D.nm := by simp [ms6, List.drop_drop]
  rw [ms4, rounds, e, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem ms4_length (h : D.Ok) : D.ms4.length = 4 := by
  have := h.1
  have := h.2.2.2.2.2.2.1
  have : qkeccakSlotBits = 6 := by decide
  simp [ms4]; omega

theorem rounds_length (h : D.Ok) : D.rounds.length = D.nm := by
  have := h.1
  have := h.2.2.2.2.2.2.1
  have : qkeccakSlotBits = 6 := by decide
  simp [rounds, nm]; omega

/-- The rounds' words at the cursor. -/
theorem xs_ms : D.xs = ([D.committed] ++ D.Ts.flatMap ltXs) ++ D.ms4.flatMap (fun m ↦ [m.1, m.2]) ++
    D.rounds.flatMap (fun m ↦ [m.1, m.2]) ++ (D.ms6.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices) := by
  rw [xs]
  conv_lhs => rw [ms_split]
  simp only [List.flatMap_append, List.append_assoc]

theorem ts_length (h : D.Ok) : ([D.committed] ++ D.Ts.flatMap ltXs).length = D.lcur 12 := by
  rw [← pre_length h le_rfl, List.take_of_length_le (le_of_eq (ok_Ts h))]

theorem ts_flat (h : D.Ok) : (D.Ts.flatMap ltXs).length = 12 * (84 + 2 * D.ny) := by
  rw [flatMap_length_const (ltXs_length h), ok_Ts h]

/-- The point: the rounds over the pack's, the loop's and the slot's. -/
theorem point_eq : D.point = D.P4.1 ++ (D.P13.1 ++ D.P6.1) := by
  have e1 : D.g.2 = ⟨D.S4, []⟩ := (fs_eta _ rfl).symm
  have e2 : D.P4.2.2 = ⟨D.S13, []⟩ := (fs_eta _ (plainRun_nil_pend _ _ _)).symm
  have e3 : D.P13.2.2 = ⟨D.S14, []⟩ := (fs_eta _ (plainRun_nil_pend _ _ _)).symm
  have hP : D.P = plainRun (D.ms4 ++ (D.rounds ++ D.ms6)) D.v4 ⟨D.S4, []⟩ := by
    rw [← List.append_assoc, ← ms_split, ← e1]; rfl
  rw [point, hP, plainRun_append]
  change D.P4.1 ++ (plainRun (D.rounds ++ D.ms6) D.P4.2.1 D.P4.2.2).1 = _
  rw [e2, plainRun_append]
  change D.P4.1 ++ (D.P13.1 ++ (plainRun D.ms6 D.P13.2.1 D.P13.2.2).1) = _
  rw [e3]
  rfl

theorem cs_P4_length (h : D.Ok) : D.P4.1.length = 4 := by
  rw [P4, plainRun_length, ms4_length h]

theorem cs_P13_length (h : D.Ok) : D.P13.1.length = D.nm := by
  rw [P13, plainRun_length, rounds_length h]

/-! ## The claims' records -/

theorem cs_outWs_length (pre : List ℕ) (k : ℕ) : (D.outWs fs pre k).length = 22 := by
  have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 :=
    LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length _
  simp [outWs, LayerData.outW, hmu]

theorem cs_cw0_length (h : D.Ok) (rhoE wtsE : ℕ) : (D.cw0 rhoE wtsE).length = 22 := by
  simp [cw0, c0_mu h]

theorem claims_take (h : D.Ok) (rhoE wtsE : ℕ) (pre : List ℕ) :
    (D.claims fs rhoE wtsE pre).take 286 = D.claims fs rhoE wtsE pre := by
  refine List.take_of_length_le ?_
  rw [claims, List.length_append, cs_cw0_length h,
    flatMap_length_const (c := 22) fun k _ ↦ cs_outWs_length pre k]
  simp

/-- Claim `k + 1`'s record in the claims' records. -/
theorem claims_rec (h : D.Ok) (rhoE wtsE : ℕ) (pre : List ℕ) {k : ℕ} (hk : k < 12) :
    ∃ post, D.claims fs rhoE wtsE pre = (D.cw0 rhoE wtsE ++ (List.range k).flatMap (D.outWs fs pre)) ++
      D.outWs fs pre k ++ post ∧
      (D.cw0 rhoE wtsE ++ (List.range k).flatMap (D.outWs fs pre)).length = 22 * (k + 1) := by
  obtain ⟨post, hp⟩ := flatMap_range_split (D.outWs fs pre) hk
  refine ⟨post, by rw [claims, hp]; simp only [List.append_assoc], ?_⟩
  rw [List.length_append, cs_cw0_length h, flatMap_length_const (c := 22) fun k _ ↦ cs_outWs_length pre k]
  simp; ring

/-! ## The layout's entries -/

/-- Where a callee's words lie: the caller's words, the frame runs, the buffers. -/
noncomputable def src (D : VkData) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (A : VkAt) (fp : ℕ) (fps : List ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : Main.Layout :=
  D.linA A ++ (D.Lret cert fp ++ D.Lfr cert fp) ++ D.bufA fs A fp fps outs dems

theorem inLin {q : ℕ × List E} (hq : InL (D.linA A) q) : InL (D.src fs cert A fp fps outs dems) q :=
  hq.mono fun r hr ↦ by simp [src, hr]

theorem inRuns {q : ℕ × List E} (hq : InL (D.Lret cert fp ++ D.Lfr cert fp) q) :
    InL (D.src fs cert A fp fps outs dems) q :=
  hq.mono fun r hr ↦ by simp only [src, List.mem_append] at hr ⊢; tauto

theorem inBuf {q : ℕ × List E} (hq : InL (D.bufA fs A fp fps outs dems) q) :
    InL (D.src fs cert A fp fps outs dems) q :=
  hq.mono fun r hr ↦ by simp [src, hr]

theorem cs_bufA_eq : D.bufA fs A fp fps outs dems =
    [(vkB54 fs fp, (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny)),
      (D.b84 fs fp, (D.claims fs A.rhoE A.wtsE fps).take 286),
      (D.b88 fs fp, (vkEqTab (D.inst.take 4) 4).take 30)] := rfl

theorem cs_lin_cur : (A.curE, D.xs) ∈ D.linA A := List.mem_cons_of_mem _ (List.mem_cons_self ..)
theorem cs_lin_rho : (A.rhoE, D.inst ++ D.q.1) ∈ D.linA A := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
theorem cs_lin_wts : (A.wtsE, D.cs ++ D.es) ∈ D.linA A := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
theorem cs_lin_zv : (A.zvE, D.point) ∈ D.linA A := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
theorem lin_tb : (A.tbE, winTabWords) ∈ D.linA A :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))

theorem buf_claims : (D.b84 fs fp, (D.claims fs A.rhoE A.wtsE fps).take 286) ∈ D.bufA fs A fp fps outs dems := by
  rw [cs_bufA_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- Claim `k + 1`'s record, in the claims' buffer. -/
theorem rec_inL (h : D.Ok) {k : ℕ} (hk : k < 12) :
    InL (D.src fs cert A fp fps outs dems) (D.b84 fs fp + 22 * (k + 1), D.outWs fs fps k) := by
  obtain ⟨post, hp, hl⟩ := claims_rec (fs := fs) h A.rhoE A.wtsE fps hk
  exact inBuf (InL.of_eq (pre := D.cw0 A.rhoE A.wtsE ++ (List.range k).flatMap (D.outWs fs fps))
    (post := post) buf_claims (by rw [claims_take h, hp]) (by rw [hl]))

/-- The first claim's record. -/
theorem cw0_inL (h : D.Ok) :
    InL (D.src fs cert A fp fps outs dems) (D.b84 fs fp, D.cw0 A.rhoE A.wtsE) := by
  exact inBuf (InL.of_eq (pre := []) (post := (List.range 12).flatMap (D.outWs fs fps)) buf_claims
    (by rw [claims_take h, claims]; simp) (by simp))

/-! ## The callees -/

theorem S_succ (h : D.Ok) {j : ℕ} (hj : j < 12) : (D.layer (j + 1)).S = (D.layer j).betaSt (firstOf j) := by
  show (D.chain (j + 1)).2.state = _
  rw [D.layer_succ h hj]
  rfl

theorem c_succ (h : D.Ok) {j : ℕ} (hj : j < 12) : (D.layer (j + 1)).c = (D.layer j).next (firstOf j) := by
  show (D.chain (j + 1)).1 = _
  rw [D.layer_succ h hj]

/-- A layer's results: no demand, its buffers and the run of `β`'s state. -/
theorem layOut {curE rhoE wtsE tbE : ℕ} {st : E} {j : ℕ} {Lo Ld : Main.Layout} {rets : List E}
    (hfj : j < fps.length)
    (hO : (D.layKid fs cert fp curE rhoE wtsE tbE st j).Out (fps.take (j + 1)) rets Lo Ld) :
    Ld = [] ∧ ∃ rp, Lo = layerBufs (D.layer j) (firstOf j) (ptr (curE + D.lcur j)) rp
      (fps[j] + fs (layerName (firstOf j))) ++
      [(layRunAt cert (firstOf j) fps[j], cellsList ((D.layer j).betaSt (firstOf j)))] := by
  rw [take_succ_eq hfj] at hO
  simp only [layKid, lastFp_concat] at hO
  exact ⟨hO.2, hO.1.2⟩

/-- **Layer `k`'s words.** -/
theorem lay_lin (h : D.Ok) {k : ℕ} (hk : k < 12) (hfl : fps.length = 15) (hol : outs.length = 15)
    (hOut : ∀ j (hj : j < k), ∃ rp, (outs[j]'(by omega)).2 =
      layerBufs (D.layer j) (firstOf j) (ptr (A.curE + D.lcur j)) rp
        (fps[j]'(by omega) + fs (layerName (firstOf j))) ++
      [(layRunAt cert (firstOf j) (fps[j]'(by omega)), cellsList ((D.layer j).betaSt (firstOf j)))]) :
    ∀ q ∈ (D.layKid fs cert fp A.curE A.rhoE A.wtsE A.tbE A.stream k).Lin (fps.take (k + 1))
      (outs.take k) (dems.take k),
      InL (D.src fs cert A fp fps outs dems) q ∨ ∃ o ∈ outs.take k, InL o.2 q := by
  have hfk : k < fps.length := by omega
  rw [take_succ_eq hfk]
  simp only [layKid, List.dropLast_concat, lastFp_concat]
  intro q hq
  simp only [layerLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl) | hq) | rfl
  · -- the sponge's run
    rcases k with _ | j
    · exact Or.inl (inRuns (InL.of_mem (List.mem_append_right _ (List.mem_cons_self ..))))
    · obtain ⟨rp, hL⟩ := hOut j (by omega)
      refine Or.inr ⟨outs[j], getElem_mem_take (by omega) _, InL.of_mem ?_⟩
      have hsp : layerSp cert fp (fps.take (j + 1)) (j + 1) = layRunAt cert (firstOf j) fps[j] := by
        simp only [layerSp, cs_getD_take_lt (Nat.lt_succ_self j) (by omega : j < fps.length)]
      rw [hL, hsp, S_succ h (by omega)]
      exact List.mem_append_right _ (List.mem_singleton_self _)
  · -- the next claim's record
    have := rec_inL (fs := fs) (cert := cert) (A := A) (fp := fp) (fps := fps) (outs := outs) (dems := dems) h hk
    simp only [outWs, layBase, getD_eq_get hfk] at this
    exact Or.inl this
  · -- the words at the cursor
    exact Or.inl (inLin (InL.of_eq cs_lin_cur (xs_layer h hk) (by rw [pre_length h hk.le])))
  · -- the claim's layout
    rcases k with _ | j
    · simp only [CL, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      have hτ := h.2.2.1
      have hτ1 := h.1
      rcases hq with rfl | rfl | rfl
      · exact Or.inl (cw0_inL h)
      · refine Or.inl (inLin (InL.of_eq (pre := D.inst.take 4) (post := []) cs_lin_rho ?_ ?_))
        · show _ = D.inst.take 4 ++ (D.inst.drop 4 ++ D.q.1) ++ []
          rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
        · simp [inst]; omega
      · exact Or.inl (inLin (InL.of_eq (pre := []) (post := D.es) cs_lin_wts (by simp) (by simp)))
    · have hj : j < 12 := by omega
      have hfj : j < fps.length := by omega
      have hb : layBase fs (fps.take (j + 1)) j = fps[j] + fs (layerName (firstOf j)) := by
        simp only [layBase, cs_getD_take_lt (Nat.lt_succ_self j) hfj]
      have hw : D.outWs fs (fps.take (j + 1)) j = D.outWs fs fps j := by
        simp only [outWs, layBase, cs_getD_take_lt (Nat.lt_succ_self j) hfj, getD_eq_get hfj]
      have hok := CL_ok (fs := fs) h fp A.rhoE A.wtsE (fps.take (j + 1)) (k := j + 1) (by omega)
      have hf1 : firstOf (j + 1) = 0 := rfl
      simp only [ClaimLay.Ok, hf1, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at hok
      have hwts := hok.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [CL] at hwts
      simp only [CL, ClaimLay.L, hf1, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, hb, hw] at hq
      obtain ⟨rp, hL⟩ := hOut j (by omega)
      have hmem : outs[j] ∈ outs.take (j + 1) := getElem_mem_take (by omega) _
      rcases hq with (rfl | rfl | rfl) | rfl | rfl
      · exact Or.inl (rec_inL h hj)
      · refine Or.inr ⟨outs[j], hmem, InL.of_mem ?_⟩
        rw [hL, layerBufs_eq, c_succ h hj]
        exact List.mem_append_left _ (List.mem_cons_self ..)
      · refine Or.inr ⟨outs[j], hmem, InL.of_mem ?_⟩
        rw [hL, layerBufs_eq]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      · refine Or.inr ⟨outs[j], hmem, InL.of_mem ?_⟩
        rw [hL, layerBufs_eq]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · refine Or.inr ⟨outs[j], hmem, InL.of_mem ?_⟩
        rw [hL, layerBufs_eq, hwts]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  · -- the window tables
    exact Or.inl (inLin (InL.of_mem lin_tb))

/-- **The plain rounds over the pack's words.** -/
theorem kid4_lin (h : D.Ok) :
    ∀ q ∈ (D.kid4 cert fp A.curE A.zvE A.tbE).Lin (fps.take 13) (outs.take 12) (dems.take 12),
      InL (D.src fs cert A fp fps outs dems) q := by
  intro q hq
  simp only [kid4, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact inRuns (InL.of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact inLin (InL.of_eq (pre := [D.committed] ++ D.Ts.flatMap ltXs)
      (post := D.rounds.flatMap (fun m ↦ [m.1, m.2]) ++ (D.ms6.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices))
      cs_lin_cur (by rw [xs_ms]; simp only [List.append_assoc]) (by rw [ts_length h]))
  · exact inLin (InL.of_eq (pre := []) (post := D.P13.1 ++ D.P6.1) cs_lin_zv (by rw [point_eq]; simp)
      (by simp))

theorem tE4_take {q : ℕ} {S : KeccakState} (hol : 12 < outs.length) (h12 : (outs[12]).2 = [(q, cellsList S)]) :
    tE4 (outs.take 13) = q ∧ tE4 outs = q := by
  have e1 : (outs.take 13).getD 12 ([], []) = outs[12] := cs_getD_take_lt (by norm_num) hol
  have e2 : outs.getD 12 ([], []) = outs[12] := getD_eq_get hol
  refine ⟨?_, ?_⟩
  · simp only [tE4]; rw [e1, h12]; rfl
  · simp only [tE4]; rw [e2, h12]; rfl

/-- **The opening loop's words.** -/
theorem kidL_lin (h : D.Ok) (hfl : fps.length = 15) (hol : outs.length = 15) (hdl : dems.length = 15)
    {q4 : ℕ} (h12 : (outs[12]'(by omega)).2 = [(q4, cellsList D.S13)])
    (hL11 : ∃ rp, (outs[11]'(by omega)).2 =
      layerBufs (D.layer 11) (firstOf 11) (ptr (A.curE + D.lcur 11)) rp
        (fps[11]'(by omega) + fs (layerName (firstOf 11))) ++
      [(layRunAt cert (firstOf 11) (fps[11]'(by omega)), cellsList ((D.layer 11).betaSt (firstOf 11)))])
    {ws : List E} (hd : dems[13]'(by omega) = [(vkB54 fs fp + 5, ws)]) (hws : ws.length = 5 * D.nm) :
    ∀ q ∈ (D.kidL fs cert fp A.curE A.rhoE A.zvE A.tbE).Lin (fps.take 14) (outs.take 13) (dems.take 13) ++
        dems[13]'(by omega),
      InL (D.src fs cert A fp fps outs dems) q ∨ ∃ o ∈ outs.take 13, InL o.2 q := by
  have hτ := h.2.2.1
  have hτ1 := h.1
  obtain ⟨t1, t2⟩ := tE4_take (by omega) h12
  have hown : (D.rec0 A.curE outs ++ ((dems.getD 13 []).headD (0, [])).2).take (5 * D.ny) =
      D.rec0 A.curE outs ++ ws := by
    rw [getD_eq_get (by omega), hd, List.headD_cons]
    refine List.take_of_length_le ?_
    simp only [rec0, List.length_append, List.length_cons, List.length_nil, hws, ny, nm]
    omega
  have hb0 : (vkB54 fs fp, D.rec0 A.curE outs ++ ws) ∈ D.bufA fs A fp fps outs dems := by
    rw [cs_bufA_eq, hown]; exact List.mem_cons_self ..
  have hdrop : (fps.take 14).dropLast = fps.take 13 := by
    rw [take_succ_eq (by omega : 13 < fps.length), List.dropLast_concat]
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [kidL, olLin, hdrop, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · -- the first record
      refine Or.inl (inBuf (InL.of_eq (pre := []) (post := ws) hb0 ?_ (by simp)))
      simp [rec0, t1, t2]
    · -- the run the rounds over the pack return
      refine Or.inr ⟨outs[12], getElem_mem_take (by omega) _, InL.of_mem ?_⟩
      rw [h12, t1]; exact List.mem_cons_self ..
    · -- the rounds' words
      refine Or.inl (inLin (InL.of_eq
        (pre := [D.committed] ++ D.Ts.flatMap ltXs ++ D.ms4.flatMap (fun m ↦ [m.1, m.2]))
        (post := D.ms6.flatMap (fun m ↦ [m.1, m.2]) ++ D.slices) cs_lin_cur
        (by rw [xs_ms]) ?_))
      simp only [List.length_append, List.length_singleton, flatMap_pairs_length, ts_flat h, ms4_length h, lcur]
      omega
    · -- the loop's challenges
      refine Or.inl (inLin (InL.of_eq (pre := D.P4.1) (post := D.P6.1) cs_lin_zv
        (by rw [point_eq, List.append_assoc]; rfl) ?_))
      rw [cs_P4_length h]
    · -- the last layer's pack challenges
      obtain ⟨rp, hL⟩ := hL11
      have hm : (fps[11] + fs (layerName (firstOf 11)), (D.layer 11).chs (firstOf 11)) ∈ (outs[11]).2 := by
        rw [hL, layerBufs_eq]; exact List.mem_append_left _ (List.mem_cons_self ..)
      refine Or.inr ⟨outs[11], getElem_mem_take (by omega) _,
        InL.of_eq (pre := []) (post := D.lps.drop D.rounds.length) hm (by simp [lps]) ?_⟩
      simp only [layBase, cs_getD_take_lt (by norm_num : 11 < 13) (by omega : 11 < fps.length), List.length_nil,
        Nat.add_zero]
    · -- the coordinates past the pack's
      refine Or.inl (inLin (InL.of_eq (pre := (D.inst ++ D.q.1).take 4)
        (post := ((D.inst ++ D.q.1).drop 4).drop D.rounds.length) cs_lin_rho ?_ ?_))
      · simp only [pts, List.append_assoc, List.take_append_drop]
      · simp [inst]; omega
  · rw [hd] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact Or.inl (inBuf (InL.of_eq (pre := D.rec0 A.curE outs) (post := []) hb0 (by simp) (by simp [rec0])))

/-- **The plain rounds over the slot's words.** -/
theorem kid6_lin (h : D.Ok) (hfl : fps.length = 15) (hol : outs.length = 15)
    (h13 : (outs[13]'(by omega)).2 =
      [(olEnd fs cert D.nm 0 (fps[13]'(by omega)), cellsList D.S14)]) :
    ∀ q ∈ (D.kid6 fs cert A.curE A.zvE A.tbE).Lin (fps.take 15) (outs.take 14) (dems.take 14),
      InL (D.src fs cert A fp fps outs dems) q ∨ ∃ o ∈ outs.take 14, InL o.2 q := by
  have hτ1 := h.1
  have hdrop : (fps.take 15).dropLast = fps.take 14 := by
    rw [take_succ_eq (by omega : 14 < fps.length), List.dropLast_concat]
  intro q hq
  simp only [kid6, hdrop, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine Or.inr ⟨outs[13], getElem_mem_take (by omega) _, InL.of_mem ?_⟩
    have e : D.tEnd fs cert (fps.take 14) = olEnd fs cert D.nm 0 fps[13] := by
      simp only [tEnd, cs_getD_take_lt (by norm_num : 13 < 14) (by omega : 13 < fps.length)]
    rw [h13, e]; exact List.mem_cons_self ..
  · refine Or.inl (inLin (InL.of_eq (pre := ([D.committed] ++ D.Ts.flatMap ltXs) ++
        D.ms4.flatMap (fun m ↦ [m.1, m.2]) ++ D.rounds.flatMap (fun m ↦ [m.1, m.2])) (post := D.slices)
      cs_lin_cur (by rw [xs_ms]; simp only [List.append_assoc]) ?_))
    simp only [List.length_append, List.length_singleton, flatMap_pairs_length, ts_flat h, ms4_length h,
      rounds_length h, lcur]
    omega
  · refine Or.inl (inLin (InL.of_eq (pre := D.P4.1 ++ D.P13.1) (post := []) cs_lin_zv ?_ ?_))
    · rw [point_eq]; simp
    · rw [List.length_append, cs_P4_length h, cs_P13_length h]; simp only [nm]; omega

/-- **The callees' words are in memory, within the regions they may read.** -/
theorem kids_lins (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems) :
    Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems)) ∧
      RegionsOk (fun i => Main.RegionL (D.linA A) i ∨ Main.RegionL ([] : Main.Layout) i ∨
          Main.RegionL (D.Lret cert fp ++ D.Lfr cert fp) i ∨ Main.RegionL (D.bufA fs A fp fps outs dems) i)
        (fun _ => False) (D.kidsAt fs cert A fp fps outs dems) outs := by
  have hfl := hc.fps_len
  have hol := hc.outs_len
  have hdl := hc.dems_len
  have hkl : (D.kidsA fs cert A fp).length = 15 := kids_length ..
  have htk : ∀ k ∈ D.kidsA fs cert A fp, k.taken = true := by
    intro k hk
    simp only [kidsA, kids, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with ⟨a, -, rfl⟩ | rfl | rfl | rfl <;> rfl
  have hO := outsOk_atAllO [] [] [] (D.kidsA fs cert A fp) fps outs dems hc.outs_ok
  -- each callee's results
  have hOl : ∀ j (hj : j < 12), dems[j]'(by omega) = [] ∧ ∃ rp, (outs[j]'(by omega)).2 =
      layerBufs (D.layer j) (firstOf j) (ptr (A.curE + D.lcur j)) rp
        (fps[j]'(by omega) + fs (layerName (firstOf j))) ++
      [(layRunAt cert (firstOf j) (fps[j]'(by omega)), cellsList ((D.layer j).betaSt (firstOf j)))] := by
    intro j hj
    have := hO j (by omega) (by omega) (by omega) (by omega) (htk _ (List.getElem_mem ..))
    rw [show (D.kidsA fs cert A fp)[j] = D.layKid fs cert fp A.curE A.rhoE A.wtsE A.tbE A.stream j from
      kids_layer _ _ _ _ _ _ _ hj _, List.nil_append] at this
    exact layOut (by omega) this
  have h12 := hO 12 (by omega) (by omega) (by omega) (by omega) (htk _ (List.getElem_mem ..))
  rw [show (D.kidsA fs cert A fp)[12] = D.kid4 cert fp A.curE A.zvE A.tbE from kids_12 _,
    List.nil_append] at h12
  obtain ⟨⟨q4, -, h12o⟩, h12d⟩ := h12
  have h13 := hO 13 (by omega) (by omega) (by omega) (by omega) (htk _ (List.getElem_mem ..))
  rw [show (D.kidsA fs cert A fp)[13] = D.kidL fs cert fp A.curE A.rhoE A.zvE A.tbE from kids_13 _,
    List.nil_append] at h13
  rw [take_succ_eq (by omega : 13 < fps.length)] at h13
  simp only [kidL, OlOut, lastFp_concat, rounds_length h] at h13
  obtain ⟨-, tE', ws, rfl, h13o, h13d, hws, -⟩ := h13
  have h14 := hO 14 (by omega) (by omega) (by omega) (by omega) (htk _ (List.getElem_mem ..))
  rw [show (D.kidsA fs cert A fp)[14] = D.kid6 fs cert A.curE A.zvE A.tbE from kids_14 _,
    List.nil_append] at h14
  have h14d := h14.2
  -- the memory
  have hmo : ∀ o ∈ ([] : List (List E × Main.Layout)) ++ outs, Main.MemL rd o.2 := by
    intro o ho q hq
    refine hc.taken q (mem_takenOuts (taken_atAllO _ _ _ _ _ _ _ htk) ?_ o (by simpa using ho) q hq)
    show (atAllO [] [] [] (D.kidsA fs cert A fp) fps outs dems).length = _
    rw [length_atAllO _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    omega
  have hm : Main.MemL rd (D.src fs cert A fp fps outs dems) :=
    Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hc.lin, hc.runs⟩, hc.bufs⟩
  refine atAllO_lins hm (fun x hx ↦ ?_) [] [] [] (D.kidsA fs cert A fp) fps outs dems _ (by omega)
    (by omega) (by omega) htk (by simp) hmo ?_
  · obtain ⟨r, hr, h1, h2⟩ := hx
    simp only [src, List.mem_append] at hr
    rcases hr with (hr | hr | hr) | hr
    · exact Or.inl ⟨r, hr, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨r, List.mem_append_left _ hr, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨r, List.mem_append_right _ hr, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr, h1, h2⟩))
  intro i hi q hq
  simp only [List.nil_append] at hq ⊢
  have hi' : i < 15 := hkl ▸ hi
  rcases List.mem_append.mp hq with hq | hq
  · by_cases hil : i < 12
    · rw [show (D.kidsA fs cert A fp)[i] = D.layKid fs cert fp A.curE A.rhoE A.wtsE A.tbE A.stream i from
        kids_layer _ _ _ _ _ _ _ hil _] at hq
      exact lay_lin h hil hfl hol (fun j hj ↦ (hOl j (by omega)).2) q hq
    · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
      · rw [show (D.kidsA fs cert A fp)[12] = D.kid4 cert fp A.curE A.zvE A.tbE from kids_12 _] at hq
        exact Or.inl (kid4_lin h q hq)
      · rw [show (D.kidsA fs cert A fp)[13] = D.kidL fs cert fp A.curE A.rhoE A.zvE A.tbE from
          kids_13 _] at hq
        exact kidL_lin h hfl hol hdl h12o (hOl 11 (by norm_num)).2 h13d hws q (List.mem_append_left _ hq)
      · rw [show (D.kidsA fs cert A fp)[14] = D.kid6 fs cert A.curE A.zvE A.tbE from kids_14 _] at hq
        exact kid6_lin h hfl hol h13o q hq
  · by_cases hil : i < 12
    · rw [(hOl i hil).1] at hq; simp at hq
    · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
      · rw [h12d] at hq; simp at hq
      · exact kidL_lin h hfl hol hdl h12o (hOl 11 (by norm_num)).2 h13d hws q (List.mem_append_right _ hq)
      · rw [h14d] at hq; simp at hq

end VkData

end
end LeanVM.Guest.Functions.VerifySub
