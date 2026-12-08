import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0050
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23421,3,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-12916323731298583,-9780955140672142),(-2719696793371279,0),(-2152720621883098,0)]),((768,23421,4,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8794423988186096),(-2719696793371279,0),(-2152720621883098,0)]),((768,23421,7,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8613700660035211),(-2719696793371279,0),(-2152720621883098,0)]),((768,23421,9,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-9042966482693598),(-2719696793371279,0),(-2152720621883098,0)]),((768,23433,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8314926096147929),(-8072702332061615,-7534522176590841),(-13456979785700501,-10878787173485114),(-12224143527001830,-10344013901060452),(-2719696793371279,0),(-2152720621883098,0)]),((768,23433,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8202396633842659),(-8610882487532389,-8072702332061615),(-13575514527892892,-10878787173485114),(-12657747937397240,-10601788414516093),(-2719696793371279,0),(-2152720621883098,0)]),((768,23433,3,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8850651969965772),(-2719696793371279,0),(-2152720621883098,0)]),((768,23437,0,0),[(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-12916323731298583,-10603129406341139),(-2719696793371279,0),(-2152720621883098,0)]),((768,23437,1,0),[(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-12916323731298583,-10962432349220280),(-2719696793371279,0),(-2152720621883098,0)]),((768,23437,2,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8789836081173701),(-2719696793371279,0),(-2152720621883098,0)]),((768,23445,0,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5919981710178518),(-19037877553598949,-16318180760227671),(-11157483609369667,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23445,2,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12362032938952809,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23449,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7532037630748413,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((768,23449,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-7916245839854883,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((768,23449,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-8299590798984779,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]),((768,23449,9,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-1038649689677739),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23421S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23421S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23421S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23421S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23421S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23421S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23421S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23421S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23421S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23421S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23421S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23421S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23433S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23433S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23433S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23433S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23433S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23433S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23433S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23433S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23433S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23437S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23437S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23437S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23437S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23437S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23437S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23437S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23437S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23437S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23445S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23445S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23445S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23445S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23445S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23445S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23449S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23449S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L23449S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23449S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23449S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L23449S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23449S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23449S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L23449S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23449S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23449S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0050
