module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XSteps1
public import X86.Code.F.Hash_th_2
import all X86.Pilot.NewCall0W5

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's leaf

`s1334`: the tweak `(2, 0, index)` at frame 1216, `th` over the chain ends at 2240 into frame 634: the bottom key's
leaf (`leafB`). `ds_bytes`: 16-byte values in a row as one byte string.
-/

namespace X86.Pilot.NewCall0XSteps10

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit10
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W5

/-- The tweak's stores of `w1334`. -/
theorem w1334_wr : (NewCall0XW1367.wrN w1334.S0 0 1232 4 (.lit 0) &&
    NewCall0XW1367.wrN w1334.S0 0 1236 4 (.un .trunc .W32 (.load 0 40 8)) &&
    NewCall0XW1367.wrN w1334.S0 0 1240 2 (.lit 2)) = true := by
  decide +kernel

@[expose] public section

/-- **16-byte values in a row** as one byte string. -/
theorem ds_bytes {d : DataMem} {a : BitVec 64} {f : Nat → List UInt8} :
    ∀ n, DsAt d a n f → bytesOf d a (16 * n) = (List.range n).flatMap f
  | 0, _ => rfl
  | n + 1, h => by
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, bytesOf_add, ds_bytes n fun j hj => h j (by omega),
      h n (by omega), List.range_succ, List.flatMap_append]
    simp

variable [AllocModel] [XHost]

/-- **The leaf** (1334 to 1344). -/
theorem s1334 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_2.sym) XmssTh.Pre XmssTh.Post) : S1334 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1344)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hm : Match E NewCall0W5.S1334 st.data := by
    have h0' : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1334_ok with kp ax bx cx dx si di sp r8 r12 r13 ra l1236 l1232 l1240 ww rg
  ok_split w1334_wr with w0 w1 w2
  walk_open hp w1334 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hidx : E.load 0 40 8 = BitVec.ofNat 64 (idxN m.dmem (xT m i)) :=
    (hld 24 (by decide)).trans (hX.ws (24, BitVec.ofNat 64 (idxN m.dmem (xT m i))) (by simp [tbF, tbT]))
  have he64 : idxN m.dmem (xT m i) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have htw : HashHasher.twOf st1.data = R m + BitVec.ofNat 64 1232 := (reg_of hm1 dx).trans (eval_ptr rfl 1232)
  have haddr : HashHasher.addrB st1.data =
      addrT 2 (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) (BitVec.ofNat 64 (idxN m.dmem (xT m i))) := by
    refine addr_of htw (fun j hj => ?_) (fun j hj => ?_) ?_ ?_ (by decide)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, wr_get hm1 rfl w0 (by decide) hj]
      rfl
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1232 + (4 + j) = 1236 + j by omega,
        wr_get hm1 rfl w1 (by decide) hj]
      show some (byteOf (UnOp.apply .trunc .W32 (E.load 0 40 8)) j) = _
      rw [byteOf_trunc32 _ hj, hidx]
    · have := wr_get hm1 (b := R m) (sz := 3392) rfl w2 (by decide) (j := 0) (by decide)
      have b20 : byteOf (BitVec.ofNat 64 2) 0 = 2 := by decide
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this.trans (congrArg some b20)
    · have := wr_get hm1 (b := R m) (sz := 3392) rfl w2 (by decide) (j := 1) (by decide)
      have b21 : byteOf (BitVec.ofNat 64 2) 1 = 0 := by decide
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this.trans (congrArg some b21)
  -- The chain ends, kept by the walk.
  have hends : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) (16 * 58) =
      (List.range 58).flatMap fun c =>
        chEnd m.dmem (xT m i) 0 (idxN m.dmem (xT m i)) c (WotsCodeword.digit (dgB m.dmem (xT m i)) c) := by
    refine ds_bytes 58 fun j hj => ?_
    refine Eq.trans ?_ (hX.ends j hj)
    unfold bytesOf
    refine List.map_congr_left fun t ht => ?_
    have ht' := List.mem_range.mp ht
    rw [sp_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    refine hf1 _ fun ⟨p, hp, q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [r_off hpre (by omega)] at q1 q2
    rcases hp with rfl | rfl <;> dsimp only at q1 q2 <;> omega
  refine th_call hth hpre hx h0 hB hX.xh.h hf1 (by decide) (by decide) hk1 hm1.df hsp1
    (oo := 634) (ot := 1216) (op := 2240) (n := 928) (by decide) (by decide) (by decide) (by decide)
    ((reg_of hm1 di).trans ((eval_ptr rfl 650).trans (sp_r m 634).symm))
    ((reg_of hm1 si).trans ((hld 72 (by decide)).trans (hX.ws (72, xT m i + BitVec.ofNat 64 16) (by simp [tbF, tbT]))))
    ((reg_of hm1 dx).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (reg_of hm1 r8) hpc1
    fun st2 hpc2 hB2 H2 hcs hkf hb2 => ?_
  have hK2 : ∀ o, 16 ≤ o → o < 3392 → (o < 650 ∨ 666 ≤ o) → (o < 1232 ∨ 1242 ≤ o) →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 h4 => by
      refine (hkf o h1 h2 (by omega)).trans (hf1 _ ?_)
      rintro ⟨p, hp', q1, q2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [r_off hpre h2] at q1 q2
      rcases hp' with rfl | rfl <;> dsimp only at q1 q2 <;> omega
  refine .done _ ⟨hpc2, ⟨hB2, H2⟩, ws_keep hX.ws fun p hp j hj => ?_, hX.ok, ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
  · have := tbF_off p hp
    exact hK2 _ (by omega) (by omega) (by omega) (by omega)
  · rw [← hX.tag, sp_r]
    exact hK2 _ (by decide) (by decide) (by decide) (by decide)
  · rw [← hX.cw1 j hj, sp_add]
    exact hK2 _ (by omega) (by omega) (by omega) (by omega)
  · rw [hb2, haddr, hends]
    rfl
  · exact (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
  · exact (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
  · exact (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm))

end

end X86.Pilot.NewCall0XSteps10
