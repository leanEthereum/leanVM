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


/-! ## The tables' resizes and copies

Each table's dispatch resizes the table's chunks and collects their pointers by the same code but
for the table's place in the `RowSet` and its rows' size: the `MUL`, `SET`, `DEREF` and `JUMP`
tables'. A table's segment runs from its chunk count (the `SET` table's `.LBB507_222`) to its job
(`.LBB507_254`, directive 203). -/

theorem ne_nil_of_length {α : Type} {l : List α} {n : Nat} (h : l.length = n) (hn : 0 < n) : l ≠ [] :=
  fun e ↦ by rw [e] at h; simp at h; omega

theorem append_ne_nil {α : Type} {a b : List α} (h : a ≠ []) : a ++ b ≠ [] :=
  fun e ↦ h (List.append_eq_nil_iff.mp e).1

def setRsz : List Directive := b271 ++ (b272 ++ (b273 ++ (b274 ++ (b275 ++ (b276 ++ (b277 ++ (b278 ++ (b279 ++ (b280 ++ (b281 ++ (b282 ++ (b283 ++ (b284 ++ (b285 ++ (b286 ++ (b287 ++ (b288 ++ (b289 ++ (b290 ++ (b291 ++ (b292 ++ (b293 ++ (b294 ++ (b295 ++ (b296 ++ (b297 ++ (b298 ++ (b299 ++ (b300 ++ (b301 ++ (b302 ++ (b303 ++ (b304 ++ (b305))))))))))))))))))))))))))))))))))

theorem setRsz_in_code : setRsz.IsInfixAt code b271Offset := by
  have h305 : b305.IsInfixAt code b305Offset := b305_in_code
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
  exact h271

def mulRsz : List Directive := b141 ++ (b142 ++ (b143 ++ (b144 ++ (b145 ++ (b146 ++ (b147 ++ (b148 ++ (b149 ++ (b150 ++ (b151 ++ (b152 ++ (b153 ++ (b154 ++ (b155 ++ (b156 ++ (b157 ++ (b158 ++ (b159 ++ (b160 ++ (b161 ++ (b162 ++ (b163 ++ (b164 ++ (b165 ++ (b166 ++ (b167 ++ (b168 ++ (b169 ++ (b170 ++ (b171 ++ (b172 ++ (b173 ++ (b174 ++ (b175))))))))))))))))))))))))))))))))))

theorem mulRsz_in_code : mulRsz.IsInfixAt code b141Offset := by
  have h175 : b175.IsInfixAt code b175Offset := b175_in_code
  have h174 := isInfixAt_append_of' b174_in_code b174_next h175
  have h173 := isInfixAt_append_of' b173_in_code b173_next h174
  have h172 := isInfixAt_append_of' b172_in_code b172_next h173
  have h171 := isInfixAt_append_of' b171_in_code b171_next h172
  have h170 := isInfixAt_append_of' b170_in_code b170_next h171
  have h169 := isInfixAt_append_of' b169_in_code b169_next h170
  have h168 := isInfixAt_append_of' b168_in_code b168_next h169
  have h167 := isInfixAt_append_of' b167_in_code b167_next h168
  have h166 := isInfixAt_append_of' b166_in_code b166_next h167
  have h165 := isInfixAt_append_of' b165_in_code b165_next h166
  have h164 := isInfixAt_append_of' b164_in_code b164_next h165
  have h163 := isInfixAt_append_of' b163_in_code b163_next h164
  have h162 := isInfixAt_append_of' b162_in_code b162_next h163
  have h161 := isInfixAt_append_of' b161_in_code b161_next h162
  have h160 := isInfixAt_append_of' b160_in_code b160_next h161
  have h159 := isInfixAt_append_of' b159_in_code b159_next h160
  have h158 := isInfixAt_append_of' b158_in_code b158_next h159
  have h157 := isInfixAt_append_of' b157_in_code b157_next h158
  have h156 := isInfixAt_append_of' b156_in_code b156_next h157
  have h155 := isInfixAt_append_of' b155_in_code b155_next h156
  have h154 := isInfixAt_append_of' b154_in_code b154_next h155
  have h153 := isInfixAt_append_of' b153_in_code b153_next h154
  have h152 := isInfixAt_append_of' b152_in_code b152_next h153
  have h151 := isInfixAt_append_of' b151_in_code b151_next h152
  have h150 := isInfixAt_append_of' b150_in_code b150_next h151
  have h149 := isInfixAt_append_of' b149_in_code b149_next h150
  have h148 := isInfixAt_append_of' b148_in_code b148_next h149
  have h147 := isInfixAt_append_of' b147_in_code b147_next h148
  have h146 := isInfixAt_append_of' b146_in_code b146_next h147
  have h145 := isInfixAt_append_of' b145_in_code b145_next h146
  have h144 := isInfixAt_append_of' b144_in_code b144_next h145
  have h143 := isInfixAt_append_of' b143_in_code b143_next h144
  have h142 := isInfixAt_append_of' b142_in_code b142_next h143
  have h141 := isInfixAt_append_of' b141_in_code b141_next h142
  exact h141

def derefRsz : List Directive := b402 ++ (b403 ++ (b404 ++ (b405 ++ (b406 ++ (b407 ++ (b408 ++ (b409 ++ (b410 ++ (b411 ++ (b412 ++ (b413 ++ (b414 ++ (b415 ++ (b416 ++ (b417 ++ (b418 ++ (b419 ++ (b420 ++ (b421 ++ (b422 ++ (b423 ++ (b424 ++ (b425 ++ (b426 ++ (b427 ++ (b428 ++ (b429 ++ (b430 ++ (b431 ++ (b432 ++ (b433 ++ (b434 ++ (b435 ++ (b436))))))))))))))))))))))))))))))))))

theorem derefRsz_in_code : derefRsz.IsInfixAt code b402Offset := by
  have h436 : b436.IsInfixAt code b436Offset := b436_in_code
  have h435 := isInfixAt_append_of' b435_in_code b435_next h436
  have h434 := isInfixAt_append_of' b434_in_code b434_next h435
  have h433 := isInfixAt_append_of' b433_in_code b433_next h434
  have h432 := isInfixAt_append_of' b432_in_code b432_next h433
  have h431 := isInfixAt_append_of' b431_in_code b431_next h432
  have h430 := isInfixAt_append_of' b430_in_code b430_next h431
  have h429 := isInfixAt_append_of' b429_in_code b429_next h430
  have h428 := isInfixAt_append_of' b428_in_code b428_next h429
  have h427 := isInfixAt_append_of' b427_in_code b427_next h428
  have h426 := isInfixAt_append_of' b426_in_code b426_next h427
  have h425 := isInfixAt_append_of' b425_in_code b425_next h426
  have h424 := isInfixAt_append_of' b424_in_code b424_next h425
  have h423 := isInfixAt_append_of' b423_in_code b423_next h424
  have h422 := isInfixAt_append_of' b422_in_code b422_next h423
  have h421 := isInfixAt_append_of' b421_in_code b421_next h422
  have h420 := isInfixAt_append_of' b420_in_code b420_next h421
  have h419 := isInfixAt_append_of' b419_in_code b419_next h420
  have h418 := isInfixAt_append_of' b418_in_code b418_next h419
  have h417 := isInfixAt_append_of' b417_in_code b417_next h418
  have h416 := isInfixAt_append_of' b416_in_code b416_next h417
  have h415 := isInfixAt_append_of' b415_in_code b415_next h416
  have h414 := isInfixAt_append_of' b414_in_code b414_next h415
  have h413 := isInfixAt_append_of' b413_in_code b413_next h414
  have h412 := isInfixAt_append_of' b412_in_code b412_next h413
  have h411 := isInfixAt_append_of' b411_in_code b411_next h412
  have h410 := isInfixAt_append_of' b410_in_code b410_next h411
  have h409 := isInfixAt_append_of' b409_in_code b409_next h410
  have h408 := isInfixAt_append_of' b408_in_code b408_next h409
  have h407 := isInfixAt_append_of' b407_in_code b407_next h408
  have h406 := isInfixAt_append_of' b406_in_code b406_next h407
  have h405 := isInfixAt_append_of' b405_in_code b405_next h406
  have h404 := isInfixAt_append_of' b404_in_code b404_next h405
  have h403 := isInfixAt_append_of' b403_in_code b403_next h404
  have h402 := isInfixAt_append_of' b402_in_code b402_next h403
  exact h402

def jumpRsz : List Directive := b532 ++ (b533 ++ (b534 ++ (b535 ++ (b536 ++ (b537 ++ (b538 ++ (b539 ++ (b540 ++ (b541 ++ (b542 ++ (b543 ++ (b544 ++ (b545 ++ (b546 ++ (b547 ++ (b548 ++ (b549 ++ (b550 ++ (b551 ++ (b552 ++ (b553 ++ (b554 ++ (b555 ++ (b556 ++ (b557 ++ (b558 ++ (b559 ++ (b560 ++ (b561 ++ (b562 ++ (b563 ++ (b564 ++ (b565 ++ (b566))))))))))))))))))))))))))))))))))

theorem jumpRsz_in_code : jumpRsz.IsInfixAt code b532Offset := by
  have h566 : b566.IsInfixAt code b566Offset := b566_in_code
  have h565 := isInfixAt_append_of' b565_in_code b565_next h566
  have h564 := isInfixAt_append_of' b564_in_code b564_next h565
  have h563 := isInfixAt_append_of' b563_in_code b563_next h564
  have h562 := isInfixAt_append_of' b562_in_code b562_next h563
  have h561 := isInfixAt_append_of' b561_in_code b561_next h562
  have h560 := isInfixAt_append_of' b560_in_code b560_next h561
  have h559 := isInfixAt_append_of' b559_in_code b559_next h560
  have h558 := isInfixAt_append_of' b558_in_code b558_next h559
  have h557 := isInfixAt_append_of' b557_in_code b557_next h558
  have h556 := isInfixAt_append_of' b556_in_code b556_next h557
  have h555 := isInfixAt_append_of' b555_in_code b555_next h556
  have h554 := isInfixAt_append_of' b554_in_code b554_next h555
  have h553 := isInfixAt_append_of' b553_in_code b553_next h554
  have h552 := isInfixAt_append_of' b552_in_code b552_next h553
  have h551 := isInfixAt_append_of' b551_in_code b551_next h552
  have h550 := isInfixAt_append_of' b550_in_code b550_next h551
  have h549 := isInfixAt_append_of' b549_in_code b549_next h550
  have h548 := isInfixAt_append_of' b548_in_code b548_next h549
  have h547 := isInfixAt_append_of' b547_in_code b547_next h548
  have h546 := isInfixAt_append_of' b546_in_code b546_next h547
  have h545 := isInfixAt_append_of' b545_in_code b545_next h546
  have h544 := isInfixAt_append_of' b544_in_code b544_next h545
  have h543 := isInfixAt_append_of' b543_in_code b543_next h544
  have h542 := isInfixAt_append_of' b542_in_code b542_next h543
  have h541 := isInfixAt_append_of' b541_in_code b541_next h542
  have h540 := isInfixAt_append_of' b540_in_code b540_next h541
  have h539 := isInfixAt_append_of' b539_in_code b539_next h540
  have h538 := isInfixAt_append_of' b538_in_code b538_next h539
  have h537 := isInfixAt_append_of' b537_in_code b537_next h538
  have h536 := isInfixAt_append_of' b536_in_code b536_next h537
  have h535 := isInfixAt_append_of' b535_in_code b535_next h536
  have h534 := isInfixAt_append_of' b534_in_code b534_next h535
  have h533 := isInfixAt_append_of' b533_in_code b533_next h534
  have h532 := isInfixAt_append_of' b532_in_code b532_next h533
  exact h532

/-- `do_reserve_and_handle`'s call on a table's chunks' `Vec` (the `SET` table's `.LBB507_299`). -/
def setRsv : List Directive := b358 ++ b359
def mulRsv : List Directive := b227 ++ b228
def derefRsv : List Directive := b488 ++ b489
def jumpRsv : List Directive := b618 ++ b619

/-- **A table's dispatch**, for its resize and its copy: the table's chunks' `Vec`'s header at `H` in
the `RowSet`; a chunk's bytes `cb` (`2^14` rows); the segment from its chunk count to its job
(`seg`); the reserve's call (`rsv`, its label `lRsv`), back at `seg`'s directive 17 (`lAlloc`);
`raw_vec::handle_error`'s calls for a chunk's allocation (`fail`, `lFail`) and `dst`'s (`fail2`,
`lFail2`). -/
structure Tab where
  H : Nat
  cb : Nat
  seg : List Directive
  rsv : List Directive
  fail : List Directive
  fail2 : List Directive
  lRsv : Label
  lAlloc : Label
  lFail : Label
  lFail2 : Label

/-- The `MUL` table: `RowSet.mul` at 32, 24-byte rows. -/
def mulTab : Tab := ⟨32, 393216, mulRsz, mulRsv, b848, b861, ".LRowSetAppend_191", ".LRowSetAppend_116",
  ".LRowSetAppend_690", ".LRowSetAppend_697"⟩

/-- The `SET` table: `RowSet.set` at 64, 16-byte rows. -/
def setTab : Tab := ⟨64, 262144, setRsz, setRsv, b850, b863, ".LRowSetAppend_299", ".LRowSetAppend_224",
  ".LRowSetAppend_691", ".LRowSetAppend_698"⟩

/-- The `DEREF` table: `RowSet.deref` at 96, 24-byte rows. -/
def derefTab : Tab := ⟨96, 393216, derefRsz, derefRsv, b852, b865, ".LRowSetAppend_407",
  ".LRowSetAppend_332", ".LRowSetAppend_692", ".LRowSetAppend_699"⟩

/-- The `JUMP` table: `RowSet.jump` at 128, 24-byte rows. -/
def jumpTab : Tab := ⟨128, 393216, jumpRsz, jumpRsv, b854, b867, ".LRowSetAppend_515",
  ".LRowSetAppend_440", ".LRowSetAppend_693", ".LRowSetAppend_700"⟩

/-- `T`'s segments placed: the dispatch at `k`, a chunk's failure at `k1`, the reserve at `k2`,
`dst`'s failure at `k3`. -/
structure Tab.At [Host] (T : Tab) (k k1 k2 k3 : Nat) : Prop where
  seg : Placed T.seg k
  fail : Placed T.fail k1
  rsv : Placed T.rsv k2
  fail2 : Placed T.fail2 k3

theorem mulTab_at [Host] {K : Nat} (hp : Placed code K) :
    mulTab.At (K + b141Offset) (K + b848Offset) (K + b227Offset) (K + b861Offset) :=
  ⟨Placed.infix hp mulRsz_in_code (append_ne_nil (ne_nil_of_length b141_length (by decide))),
    Placed.infix hp b848_in_code (ne_nil_of_length b848_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b227_in_code b227_next b228_in_code)
      (append_ne_nil (ne_nil_of_length b227_length (by decide))),
    Placed.infix hp b861_in_code (ne_nil_of_length b861_length (by decide))⟩

theorem setTab_at [Host] {K : Nat} (hp : Placed code K) :
    setTab.At (K + b271Offset) (K + b850Offset) (K + b358Offset) (K + b863Offset) :=
  ⟨Placed.infix hp setRsz_in_code (append_ne_nil (ne_nil_of_length b271_length (by decide))),
    Placed.infix hp b850_in_code (ne_nil_of_length b850_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b358_in_code b358_next b359_in_code)
      (append_ne_nil (ne_nil_of_length b358_length (by decide))),
    Placed.infix hp b863_in_code (ne_nil_of_length b863_length (by decide))⟩

theorem derefTab_at [Host] {K : Nat} (hp : Placed code K) :
    derefTab.At (K + b402Offset) (K + b852Offset) (K + b488Offset) (K + b865Offset) :=
  ⟨Placed.infix hp derefRsz_in_code (append_ne_nil (ne_nil_of_length b402_length (by decide))),
    Placed.infix hp b852_in_code (ne_nil_of_length b852_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b488_in_code b488_next b489_in_code)
      (append_ne_nil (ne_nil_of_length b488_length (by decide))),
    Placed.infix hp b865_in_code (ne_nil_of_length b865_length (by decide))⟩

theorem jumpTab_at [Host] {K : Nat} (hp : Placed code K) :
    jumpTab.At (K + b532Offset) (K + b854Offset) (K + b618Offset) (K + b867Offset) :=
  ⟨Placed.infix hp jumpRsz_in_code (append_ne_nil (ne_nil_of_length b532_length (by decide))),
    Placed.infix hp b854_in_code (ne_nil_of_length b854_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b618_in_code b618_next b619_in_code)
      (append_ne_nil (ne_nil_of_length b618_length (by decide))),
    Placed.infix hp b867_in_code (ne_nil_of_length b867_length (by decide))⟩

end

end ProverX64V3Clmul.Trace.Append
