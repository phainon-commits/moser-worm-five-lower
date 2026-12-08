import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0280
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0280
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,35340,0,0),[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-492667137924538)]),((768,35340,1,0),[(69563337894946331,70152857707615368),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(-9858900875970885,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-430959896694218)]),((768,35346,1,0),[(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-48987634730744)]),((768,35351,14,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-329783828905563)]),((768,35354,1,0),[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4091024505219115,-2152720621883098)]),((768,35356,1,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-394276816721389)]),((768,35356,4,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4295071435408196,-2152720621883098)]),((768,35356,5,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-357882687700653)]),((768,35356,6,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-346242503959766)]),((768,35375,1,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4250715662822210,-2152720621883098)]),((768,35375,3,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-207771587224901)]),((768,35375,4,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-207650530466918)]),((768,35375,5,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-182575208317659)]),((768,35375,6,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-182451989831854)]),((768,35375,7,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-125463079859138)]),((768,35375,8,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-125337699645512)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L35340S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35340S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35340S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L35340S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35340S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35340S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L35346S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35346S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35346S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L35351S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35351S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35351S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L35354S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35354S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35354S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L35356S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35356S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35356S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L35356S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35356S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35356S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L35356S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35356S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35356S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L35356S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35356S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35356S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L35375S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L35375S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L35375S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L35375S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L35375S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L35375S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L35375S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L35375S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L35375S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0280
