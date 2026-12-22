module

public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import Bridge.Elf.X64.Basic

/-!
# `RowSet::append`'s code, by dispatch (x86-64)

`RowSet::append` (`Execute.RowSetAppend`, 4438 directives) is too long for a walk over the whole
function: the kernel would evaluate it for every walk. Each dispatch's proof walks a segment of it,
consecutive blocks placed where the function is (`Placed.infix`).

- `setSeg`: the `SET` table's dispatch, blocks 260 to 340 (from `.LBB507_213`, after the `MUL`
  dispatch's frees, past the job's publication and `drain`'s call).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- Two consecutive infixes are one. -/
theorem isInfixAt_append_of' {α : Type} {a b l : List α} {k k' : Nat} (ha : a.IsInfixAt l k)
    (hk : k + a.length = k') (hb : b.IsInfixAt l k') : (a ++ b).IsInfixAt l k := by
  subst hk
  rw [List.isInfixAt_iff_getElem?] at *
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]
    exact ha i h
  · rw [List.getElem_append_right (by omega)]
    have := hb (i - a.length) (by omega)
    rwa [show k + a.length + (i - a.length) = k + i by omega] at this

/-- **A segment of a placed function is placed**, its labels first in the program. -/
theorem Placed.infix [Host] {F G : List Directive} {k o : Nat} (hp : Placed F k)
    (h : G.IsInfixAt F o) (hG : G ≠ []) : Placed G (k + o) := by
  refine ⟨h.trans hp.1 hG, fun j hj ↦ ?_⟩
  have hF := List.isInfixAt_iff_getElem?.mp h j hj
  have hlt : o + j < F.length := by
    rcases (List.getElem?_eq_some_iff.mp hF) with ⟨hl, -⟩
    exact hl
  have hl := hp.2 (o + j) hlt
  rw [show F[o + j] = G[j] from Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hF)] at hl
  revert hl
  cases G[j] with
  | label l => simp only [labelFirst, Nat.add_assoc]; exact id
  | _ => exact fun _ ↦ trivial

/-- The `SET` table's dispatch. -/
def setSeg : List Directive := b260 ++ (b261 ++ (b262 ++ (b263 ++ (b264 ++ (b265 ++ (b266 ++ (b267 ++ (b268 ++ (b269 ++ (b270 ++ (b271 ++ (b272 ++ (b273 ++ (b274 ++ (b275 ++ (b276 ++ (b277 ++ (b278 ++ (b279 ++ (b280 ++ (b281 ++ (b282 ++ (b283 ++ (b284 ++ (b285 ++ (b286 ++ (b287 ++ (b288 ++ (b289 ++ (b290 ++ (b291 ++ (b292 ++ (b293 ++ (b294 ++ (b295 ++ (b296 ++ (b297 ++ (b298 ++ (b299 ++ (b300 ++ (b301 ++ (b302 ++ (b303 ++ (b304 ++ (b305 ++ (b306 ++ (b307 ++ (b308 ++ (b309 ++ (b310 ++ (b311 ++ (b312 ++ (b313 ++ (b314 ++ (b315 ++ (b316 ++ (b317 ++ (b318 ++ (b319 ++ (b320 ++ (b321 ++ (b322 ++ (b323 ++ (b324 ++ (b325 ++ (b326 ++ (b327 ++ (b328 ++ (b329 ++ (b330 ++ (b331 ++ (b332 ++ (b333 ++ (b334 ++ (b335 ++ (b336 ++ (b337 ++ (b338 ++ (b339 ++ (b340))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem setSeg_in_code : setSeg.IsInfixAt code b260Offset := by
  have h340 : b340.IsInfixAt code b340Offset := b340_in_code
  have h339 := isInfixAt_append_of' b339_in_code b339_next h340
  have h338 := isInfixAt_append_of' b338_in_code b338_next h339
  have h337 := isInfixAt_append_of' b337_in_code b337_next h338
  have h336 := isInfixAt_append_of' b336_in_code b336_next h337
  have h335 := isInfixAt_append_of' b335_in_code b335_next h336
  have h334 := isInfixAt_append_of' b334_in_code b334_next h335
  have h333 := isInfixAt_append_of' b333_in_code b333_next h334
  have h332 := isInfixAt_append_of' b332_in_code b332_next h333
  have h331 := isInfixAt_append_of' b331_in_code b331_next h332
  have h330 := isInfixAt_append_of' b330_in_code b330_next h331
  have h329 := isInfixAt_append_of' b329_in_code b329_next h330
  have h328 := isInfixAt_append_of' b328_in_code b328_next h329
  have h327 := isInfixAt_append_of' b327_in_code b327_next h328
  have h326 := isInfixAt_append_of' b326_in_code b326_next h327
  have h325 := isInfixAt_append_of' b325_in_code b325_next h326
  have h324 := isInfixAt_append_of' b324_in_code b324_next h325
  have h323 := isInfixAt_append_of' b323_in_code b323_next h324
  have h322 := isInfixAt_append_of' b322_in_code b322_next h323
  have h321 := isInfixAt_append_of' b321_in_code b321_next h322
  have h320 := isInfixAt_append_of' b320_in_code b320_next h321
  have h319 := isInfixAt_append_of' b319_in_code b319_next h320
  have h318 := isInfixAt_append_of' b318_in_code b318_next h319
  have h317 := isInfixAt_append_of' b317_in_code b317_next h318
  have h316 := isInfixAt_append_of' b316_in_code b316_next h317
  have h315 := isInfixAt_append_of' b315_in_code b315_next h316
  have h314 := isInfixAt_append_of' b314_in_code b314_next h315
  have h313 := isInfixAt_append_of' b313_in_code b313_next h314
  have h312 := isInfixAt_append_of' b312_in_code b312_next h313
  have h311 := isInfixAt_append_of' b311_in_code b311_next h312
  have h310 := isInfixAt_append_of' b310_in_code b310_next h311
  have h309 := isInfixAt_append_of' b309_in_code b309_next h310
  have h308 := isInfixAt_append_of' b308_in_code b308_next h309
  have h307 := isInfixAt_append_of' b307_in_code b307_next h308
  have h306 := isInfixAt_append_of' b306_in_code b306_next h307
  have h305 := isInfixAt_append_of' b305_in_code b305_next h306
  have h304 := isInfixAt_append_of' b304_in_code b304_next h305
  have h303 := isInfixAt_append_of' b303_in_code b303_next h304
  have h302 := isInfixAt_append_of' b302_in_code b302_next h303
  have h301 := isInfixAt_append_of' b301_in_code b301_next h302
  have h300 := isInfixAt_append_of' b300_in_code b300_next h301
  have h299 := isInfixAt_append_of' b299_in_code b299_next h300
  have h298 := isInfixAt_append_of' b298_in_code b298_next h299
  have h297 := isInfixAt_append_of' b297_in_code b297_next h298
  have h296 := isInfixAt_append_of' b296_in_code b296_next h297
  have h295 := isInfixAt_append_of' b295_in_code b295_next h296
  have h294 := isInfixAt_append_of' b294_in_code b294_next h295
  have h293 := isInfixAt_append_of' b293_in_code b293_next h294
  have h292 := isInfixAt_append_of' b292_in_code b292_next h293
  have h291 := isInfixAt_append_of' b291_in_code b291_next h292
  have h290 := isInfixAt_append_of' b290_in_code b290_next h291
  have h289 := isInfixAt_append_of' b289_in_code b289_next h290
  have h288 := isInfixAt_append_of' b288_in_code b288_next h289
  have h287 := isInfixAt_append_of' b287_in_code b287_next h288
  have h286 := isInfixAt_append_of' b286_in_code b286_next h287
  have h285 := isInfixAt_append_of' b285_in_code b285_next h286
  have h284 := isInfixAt_append_of' b284_in_code b284_next h285
  have h283 := isInfixAt_append_of' b283_in_code b283_next h284
  have h282 := isInfixAt_append_of' b282_in_code b282_next h283
  have h281 := isInfixAt_append_of' b281_in_code b281_next h282
  have h280 := isInfixAt_append_of' b280_in_code b280_next h281
  have h279 := isInfixAt_append_of' b279_in_code b279_next h280
  have h278 := isInfixAt_append_of' b278_in_code b278_next h279
  have h277 := isInfixAt_append_of' b277_in_code b277_next h278
  have h276 := isInfixAt_append_of' b276_in_code b276_next h277
  have h275 := isInfixAt_append_of' b275_in_code b275_next h276
  have h274 := isInfixAt_append_of' b274_in_code b274_next h275
  have h273 := isInfixAt_append_of' b273_in_code b273_next h274
  have h272 := isInfixAt_append_of' b272_in_code b272_next h273
  have h271 := isInfixAt_append_of' b271_in_code b271_next h272
  have h270 := isInfixAt_append_of' b270_in_code b270_next h271
  have h269 := isInfixAt_append_of' b269_in_code b269_next h270
  have h268 := isInfixAt_append_of' b268_in_code b268_next h269
  have h267 := isInfixAt_append_of' b267_in_code b267_next h268
  have h266 := isInfixAt_append_of' b266_in_code b266_next h267
  have h265 := isInfixAt_append_of' b265_in_code b265_next h266
  have h264 := isInfixAt_append_of' b264_in_code b264_next h265
  have h263 := isInfixAt_append_of' b263_in_code b263_next h264
  have h262 := isInfixAt_append_of' b262_in_code b262_next h263
  have h261 := isInfixAt_append_of' b261_in_code b261_next h262
  have h260 := isInfixAt_append_of' b260_in_code b260_next h261
  exact h260

/-- **The `SET` dispatch's segment, placed.** -/
theorem setSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed setSeg (K + b260Offset) :=
  Placed.infix hp setSeg_in_code fun h ↦ by
    have := congrArg List.length h
    rw [setSeg, List.length_append, b260_length] at this
    unfold b260Length at this
    rw [List.length_nil] at this
    omega

end

end ProverX64V3Clmul.Trace.Append
