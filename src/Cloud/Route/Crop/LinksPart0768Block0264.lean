import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0264
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0264
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,34862,26,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-6458161865649292,-4894346342559967),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,-497567054319117)]),((768,34862,27,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-6458161865649292,-4681076760909972),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,-280064809595333)]),((768,34863,1,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7514687603255960,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,34863,2,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7429907520414696,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,34863,3,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7516433558759499,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]),((768,34863,4,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,34863,5,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7733750615466605,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]),((768,34863,6,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-4065384972108540,-2152720621883098)]),((768,34863,7,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7801250566681634,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34863,8,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7614986009549233,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34863,9,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7715246945893606,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]),((768,34863,10,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]),((768,34863,11,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((768,34863,12,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7804281309086870,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,34863,13,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7757991510676905,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]),((768,34864,0,0),[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10538825074313705),(-7395585047222550,-6458161865649292),(-12238635570170754,-11898673470999344),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L34862S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34862S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34862S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L34862S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34862S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34862S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L34863S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L34863S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L34863S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L34863S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L34863S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L34863S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L34863S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L34863S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L34863S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L34863S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L34863S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L34863S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L34863S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34863S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34863S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L34864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L34864S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L34864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0264
