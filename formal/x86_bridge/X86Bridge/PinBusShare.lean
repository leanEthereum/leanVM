module

public import X86Bridge.PinBus

/-!
# P8d's sumcheck: `product_sumcheck(ps, alpha, slots, 1, ONE)` is `bytecodeShareA`'s

`sim_rounds`: `PSum.roundsM` at width one and scale one, on two tables of `2^k` elements, makes the moves of
`sumcheckBy shareRound shareFold` over `k` plain rounds: each round's `zero` and `infinity` sums are the round
polynomial's constant and top coefficients (the wire's), no grind (zero bits), the challenge, both tables folded
(`interp` is `foldPairsA`). At the end the second tables agree, one element each. `sim_productSumcheck`: the same for
`Bus.productSumcheck`, its result the folded slots.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open X86Bridge.BatchAD (vE)
open X86.Model (V)
open X86.Pilot.PSum (P z0)
open X86.Pilot.LeafBalanceModel (In)

/-- An element of `PSum`'s, read as `E`. -/
def pE (x : P) : E := vE (X86.Pilot.EqTableSerial.toV x)

theorem pE_z0 : pE z0 = 0 := BatchAD.vE_zero

theorem pE_xor (a b : P) : pE (X86.Pilot.LayerMulAdd.pxor a b) = pE a + pE b := by
  unfold pE
  rw [X86.Pilot.EqTableSerial.toV_xor, BatchAD.vE_xor]

theorem pE_mul (a b : P) : pE (X86.Pilot.PSum.mulX a b) = pE a * pE b := by
  unfold pE
  have h := X86.Pilot.EqTableSerial.mulF128_toV _ X86.Pilot.EqTableSerial.gSpill_ok a b
  show vE (X86.Pilot.EqTableSerial.toV (X86.Pilot.EqTableSerial.mulEl a b)) = _
  rw [← h]
  exact BatchAD.vE_mul _ _

theorem pE_ofV (c : V) : pE (X86.Pilot.PSum.ofV c) = vE c := by
  unfold pE X86.Pilot.PSum.ofV X86.Pilot.EqTableSerial.toV
  rw [BatchAD.vE_pair]
  rfl

theorem pE_one : pE (X86.Pilot.PSum.ofV X86.Pilot.StackOpenModel.oneE) = 1 := by
  rw [pE_ofV]
  exact BatchAD.vE_one

theorem pE_interp (c : V) (l h : P) :
    pE (X86.Pilot.MlFold.interp (X86.Pilot.PSum.ofV c).1 (X86.Pilot.PSum.ofV c).2 l.1 l.2 h.1 h.2) =
      pE l * (1 + vE c) + pE h * vE c := by
  have e : X86.Pilot.MlFold.interp (X86.Pilot.PSum.ofV c).1 (X86.Pilot.PSum.ofV c).2 l.1 l.2 h.1 h.2 =
      X86.Pilot.LayerMulAdd.pxor l (X86.Pilot.PSum.mulX (X86.Pilot.PSum.ofV c) (X86.Pilot.LayerMulAdd.pxor l h)) :=
    rfl
  rw [e, pE_xor, pE_mul, pE_xor, pE_ofV]
  ring

theorem getD_pE (a : List P) (i : Nat) : (a.map pE).getD i 0 = pE (a.getD i z0) := by
  rw [← pE_z0, List.getD_map]

/-! ## The round's sums -/

theorem foldl_pxor (g : Nat → P) : ∀ (l : List Nat) (init : P),
    pE (l.foldl (fun s i => X86.Pilot.LayerMulAdd.pxor s (g i)) init) = l.foldl (fun s i => s + pE (g i)) (pE init)
  | [], _ => rfl
  | i :: l, init => by
    simp only [List.foldl_cons]
    rw [foldl_pxor g l, pE_xor]

theorem sums_fst (a b : List P) : ∀ (l : List Nat) (s : P × P),
    (l.foldl (X86.Pilot.PSum.term a b 1) s).1 =
      l.foldl (fun s i => X86.Pilot.LayerMulAdd.pxor s (X86.Pilot.PSum.mulX (a.getD i z0) (b.getD i z0))) s.1
  | [], _ => rfl
  | i :: l, s => by
    simp only [List.foldl_cons]
    exact sums_fst a b l _

theorem sums_snd (a b : List P) : ∀ (l : List Nat) (s : P × P),
    (l.foldl (X86.Pilot.PSum.term a b 1) s).2 =
      l.foldl (fun s i => X86.Pilot.LayerMulAdd.pxor s (X86.Pilot.PSum.mulX
        (X86.Pilot.LayerMulAdd.pxor (a.getD i z0) (a.getD (i + 1) z0))
        (X86.Pilot.LayerMulAdd.pxor (b.getD i z0) (b.getD (i + 1) z0)))) s.2
  | [], _ => rfl
  | i :: l, s => by
    simp only [List.foldl_cons]
    exact sums_snd a b l _

theorem lows_one (n : Nat) : X86.Pilot.PSum.lows (2 * n) (2 * n) 1 = (List.range n).map (2 * ·) := by
  unfold X86.Pilot.PSum.lows
  have h : 2 * n / (2 * 1) = n := by omega
  rw [h, Nat.min_self, List.flatMap_eq_foldl]
  have : ∀ (l : List Nat) (acc : List Nat), l.foldl (fun acc c => acc ++ (List.range 1).map fun j => 2 * 1 * c + j)
      acc = acc ++ l.map (2 * ·) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih => intro acc; rw [List.foldl_cons, ih]; simp
  rw [this]
  simp

theorem foldl_range_map (g : Nat → E) (f : Nat → Nat) (n : Nat) (init : E) :
    ((List.range n).map f).foldl (fun s i => s + g i) init = ((List.range n).map (g ∘ f)).foldl (· + ·) init := by
  rw [List.foldl_map, List.foldl_map]
  rfl

theorem arr_getD {t : Array E} {a : List P} (h : t.toList = a.map pE) (i : Nat) : t.getD i 0 = pE (a.getD i z0) := by
  rw [← getD_pE, ← h]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- A round's first sum is the round polynomial's constant coefficient. -/
theorem round_c0 {st : Array E × Array E} {a b : List P} {n : Nat} (ha : a.length = 2 * n) (hb : b.length = 2 * n)
    (h1 : st.1.toList = a.map pE) (h2 : st.2.toList = b.map pE) :
    vE (X86.Pilot.PSum.toV (X86.Pilot.PSum.mulX (X86.Pilot.PSum.ofV X86.Pilot.StackOpenModel.oneE)
      (X86.Pilot.PSum.sums a b 1).1)) = (shareRound st).headD 0 := by
  have hs : st.1.size = 2 * n := by rw [← Array.length_toList, h1, List.length_map, ha]
  show pE _ = _
  rw [pE_mul, pE_one, one_mul]
  unfold X86.Pilot.PSum.sums shareRound sumE
  rw [ha, hb, lows_one, sums_fst, foldl_pxor, foldl_range_map, hs]
  simp only [List.headD_cons, List.map_map, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
  rw [pE_z0]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, pE_mul, arr_getD h1, arr_getD h2]

/-- A round's second sum is its top coefficient. -/
theorem round_c2 {st : Array E × Array E} {a b : List P} {n : Nat} (ha : a.length = 2 * n) (hb : b.length = 2 * n)
    (h1 : st.1.toList = a.map pE) (h2 : st.2.toList = b.map pE) :
    vE (X86.Pilot.PSum.toV (X86.Pilot.PSum.mulX (X86.Pilot.PSum.ofV X86.Pilot.StackOpenModel.oneE)
      (X86.Pilot.PSum.sums a b 1).2)) = (shareRound st).getD 2 0 := by
  have hs : st.1.size = 2 * n := by rw [← Array.length_toList, h1, List.length_map, ha]
  show pE _ = _
  rw [pE_mul, pE_one, one_mul]
  unfold X86.Pilot.PSum.sums shareRound sumE
  rw [ha, hb, lows_one, sums_snd, foldl_pxor, foldl_range_map, hs]
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_map, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
  rw [pE_z0]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, pE_mul, pE_xor, arr_getD h1, arr_getD h2]

/-- The fold is `foldPairsA`. -/
theorem fold_rel {t : Array E} {a : List P} (h : t.toList = a.map pE) (c : V) :
    (foldPairsA (vE c) t).toList = (X86.Pilot.PSum.foldL a 1 (X86.Pilot.PSum.ofV c)).map pE := by
  have hs : t.size = a.length := by rw [← Array.length_toList, h, List.length_map]
  apply List.ext_getElem
  · simp [foldPairsA, X86.Pilot.PSum.foldL, hs]
  · intro q h1 h2
    simp only [foldPairsA, Array.toList_ofFn, List.getElem_ofFn, List.getElem_map, X86.Pilot.PSum.foldL,
      List.getElem_range, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_one]
    rw [pE_interp]
    have hlt : 2 * q + 1 < t.size := by simp [foldPairsA] at h1; omega
    have e1 : t[2 * q]'(by omega) = pE (a.getD (2 * q) z0) := by
      rw [← arr_getD h]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show 2 * q < t.size by omega),
        Option.getD_some]
    have e2 : t[2 * q + 1]'hlt = pE (a.getD (2 * q + 1) z0) := by
      rw [← arr_getD h]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [e1, e2]

theorem grind_share (st : Array E × Array E) : roundGrind none (shareRound st) = 0 := by
  have hs : 128 - securityBits = 3 := rfl
  have hl : Nat.log2 1 < 1 := (Nat.log2_lt (by decide)).2 (by decide)
  show grindingBits 2 = 0
  unfold grindingBits
  rw [hs]
  simp only [show ¬(2 ≤ 1) by decide, ↓reduceIte, show 2 - 1 = 1 from rfl]
  omega

theorem share_step (ms : List (Option E)) (st : Array E × Array E) :
    sumcheckBy shareRound shareFold (none :: ms) st =
      .send ((shareRound st).headD 0) (.send ((shareRound st).getD 2 0) (.sample fun c =>
        (sumcheckBy shareRound shareFold ms (shareFold st c)).bind fun r => .ret (c :: r.1, r.2))) := by
  rw [sumcheckBy, grind_share]
  rfl

/-- A simulation, the script's result mapped. -/
theorem Sim.mapR {α β β' : Type} {R : α → β → Prop} {R' : α → β' → Prop} (f : β → β')
    (hf : ∀ a b, R a b → R' a (f b)) {M : X86.Pilot.StackOpenModel.Mv α} {S : Script β} (h : Sim R M S) :
    Sim R' M (S.bind fun b => .ret (f b)) := by
  induction h with
  | ret h => exact .ret (hf _ _ h)
  | send he _ ih => exact .send he ih
  | sample _ ih => exact .sample ih
  | grind0 _ ih => exact .grind0 ih
  | hint _ ih => exact .hint ih

/-- **`product_sumcheck`'s rounds at width one are the share's sumcheck.** -/
theorem sim_rounds : ∀ (k f : Nat) (a b pt : List P) (st : Array E × Array E), a.length = 2 ^ k →
    b.length = 2 ^ k → k ≤ f → st.1.toList = a.map pE → st.2.toList = b.map pE →
    Sim (fun r s => s.2.2.toList = r.2.1.map pE ∧ r.2.1.length = 1)
      (X86.Pilot.PSum.roundsM (X86.Pilot.PSum.ofV X86.Pilot.StackOpenModel.oneE) 1 f a b pt)
      (sumcheckBy shareRound shareFold (List.replicate k none) st)
  | 0, f, a, b, pt, st, ha, hb, _, _, h2 => by
    have e : X86.Pilot.PSum.roundsM (X86.Pilot.PSum.ofV X86.Pilot.StackOpenModel.oneE) 1 f a b pt =
        .ret (a, b, pt) := by
      cases f with
      | zero => rfl
      | succ f => simp [X86.Pilot.PSum.roundsM, ha]
    rw [e]
    exact .ret ⟨h2, hb⟩
  | k + 1, f, a, b, pt, st, ha, hb, hf, h1, h2 => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hn : ¬a.length ≤ 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [List.replicate_succ, share_step]
    simp only [X86.Pilot.PSum.roundsM, hn, ↓reduceIte]
    refine .send (round_c0 (ha.trans hp) (hb.trans hp) h1 h2) (.send (round_c2 (ha.trans hp) (hb.trans hp) h1 h2)
      (.sample fun c => ?_))
    have hla : (X86.Pilot.PSum.foldL a 1 (X86.Pilot.PSum.ofV c)).length = 2 ^ k := by
      simp [X86.Pilot.PSum.foldL, ha, hp]
    have hlb : (X86.Pilot.PSum.foldL b 1 (X86.Pilot.PSum.ofV c)).length = 2 ^ k := by
      simp [X86.Pilot.PSum.foldL, hb, hp]
    exact Sim.mapR (fun r : List E × (Array E × Array E) => (vE c :: r.1, r.2)) (fun _ _ h => h)
      (sim_rounds k f' _ _ _ (shareFold st (vE c)) hla hlb (by omega) (fold_rel h1 c) (fold_rel h2 c))

theorem vE_foldl_xor : ∀ (l : List V) (init : V),
    vE (l.foldl (· ^^^ ·) init) = (l.map vE).foldl (· + ·) (vE init)
  | [], _ => rfl
  | x :: l, init => by
    simp only [List.foldl_cons, List.map_cons]
    rw [vE_foldl_xor l, BatchAD.vE_xor]

theorem map_zipWith_mulE : ∀ (a b : List V),
    (List.zipWith X86.Pilot.StackOpenModel.mulE a b).map vE = List.zipWith (· * ·) (a.map vE) (b.map vE)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by
    simp only [List.zipWith_cons_cons, List.map_cons, map_zipWith_mulE a b]
    exact congrArg (· :: _) (BatchAD.vE_mul x y)

/-- `field::dot` is `dot`. -/
theorem vE_dotE (a b : List V) : vE (X86.Pilot.StackOpenModel.dotE a b) = dot (a.map vE) (b.map vE) := by
  unfold X86.Pilot.StackOpenModel.dotE X86.Pilot.StackOpenModel.sumE dot
  rw [vE_foldl_xor, map_zipWith_mulE, BatchAD.vE_zero]

/-- **`Bus.productSumcheck` is the share's sumcheck**: on sixteen weights and slots, the result the folded slots. -/
theorem sim_productSumcheck (p w : List V) (st : Array E × Array E) (hp : p.length = 16) (hw : w.length = 16)
    (h1 : st.1.toList = p.map vE) (h2 : st.2.toList = w.map vE) :
    Sim (fun s r => r.2.2.toList = s.map vE ∧ s.length = 1) (X86.Model.LeanVmCore.Bus.productSumcheck p w)
      (sumcheckBy shareRound shareFold (List.replicate busBits none) st) := by
  have e : ∀ q : List V, (q.map X86.Pilot.PSum.ofV).map pE = q.map vE := fun q => by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => pE_ofV c
  have hs := sim_rounds 4 16 (p.map X86.Pilot.PSum.ofV) (w.map X86.Pilot.PSum.ofV) [] st (by simp [hp])
    (by simp [hw]) (by decide) (by rw [e, h1]) (by rw [e, h2])
  unfold X86.Model.LeanVmCore.Bus.productSumcheck X86.Pilot.PSum.prodSumM
  rw [List.length_map, hp, ← Script.bind_ret (sumcheckBy shareRound shareFold (List.replicate busBits none) st)]
  refine hs.bind fun r t h => .ret ⟨?_, ?_⟩
  · rw [h.1, List.map_map]
    rfl
  · rw [List.length_map]
    exact h.2

/-- The stacked bytecode's slot columns: sixteen of `2^log_bytecode` words, within the GKR's depth. -/
def PubsShape (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  (I.pubs.getD 0 []).length = 2 ^ L.logBytecode ∧ L.logBytecode ≤ busD L

/-- **`eq_sums` of the slot columns** (the core of P8d, open): at a point of the depth, the model's sums read as
`E` are `formal/`'s slots. -/
def SlotsPin (L : LeanVM.Protocol.Verifier.Layout) (I : In) : Prop :=
  ∀ zeta : List V, zeta.length = busD L →
    (X86.Pilot.LeafBalanceModel.eqSumsV (zeta.take L.logBytecode) I.pubs).map vE = (busSlots L (zeta.map vE)).toList

/-- **P8d from the slots' sums**: `prove_bytecode_share` is `bytecodeShareA`'s moves. -/
theorem share_pin {L : LeanVM.Protocol.Verifier.Layout} {I : In} (hP : PubsShape L I) (hS : SlotsPin L I) :
    SharePin L I := by
  intro alpha zeta hl hz
  obtain ⟨hn, hlb⟩ := hP
  have hlog : Nat.log2 (I.pubs.getD 0 []).length = L.logBytecode := by rw [hn, Nat.log2_two_pow]
  unfold X86.Pilot.LeafBalanceModel.shareM shareS
  simp only [hlog]
  rw [assertM_true (decide_eq_true ⟨by rw [hn]; exact (Nat.two_pow_pos _).ne', by rw [hn],
    by omega⟩)]
  have hsl := hS zeta hz
  have h16 : (X86.Pilot.LeafBalanceModel.eqSumsV (zeta.take L.logBytecode) I.pubs).length = 16 := by
    have := congrArg List.length hsl
    rw [List.length_map] at this
    rw [this, Array.length_toList]
    simp only [busSlots, bytecodeSlotsA, Array.size_ofFn]
    rfl
  refine (sim_sendE ?_).bind' fun _ _ _ => ?_
  · rw [vE_dotE, hsl]
  refine (sim_productSumcheck alpha _ ((alpha.map vE).toArray, busSlots L (zeta.map vE)) hl h16
    (by simp) hsl.symm).bind' fun s r h => ?_
  have hne : s ≠ [] := by
    intro h0
    rw [h0] at h
    exact absurd h.2 (by simp)
  rw [assertM_true (decide_eq_true hne)]
  refine .send ?_ (.ret trivial)
  rw [← BatchAD.getD_map_vE, ← h.1]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end X86Bridge.Pin

end
