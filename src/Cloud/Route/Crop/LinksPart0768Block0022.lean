import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0022
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,14962,2,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5507518997873834),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((768,15018,0,0),[(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-14837126986770609,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15018,3,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16269744366091316,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15025,0,0),[(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8187951968541816),(-10225422953944712,-9687242798473938),(-13579088584557173,-10878787173485114),(-14961222413494907,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15025,1,0),[(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-10225422953944712),(-13598483966856393,-10878787173485114),(-15420626324859657,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15025,2,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16166464216556753,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15025,3,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-10344232956146327),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15037,0,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-11273886167354476,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15037,1,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-11636559243906772,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15037,2,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21757574346970227,-19037877553598949),(-11069210894945384,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15037,3,0),[(57772941641565597,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-21757574346970227,-19037877553598949),(-11480678491876403,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15037,7,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12736464373700213,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15048,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-8610882487532389,-4440652274946783),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,15048,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-8072702332061615),(-19037877553598949,-16318180760227671),(-8610882487532389,-4954987131398526),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L14962S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14962S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14962S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L15018S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15018S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15018S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L15018S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15018S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15018S1O0.localLedger at h
  simp at h
theorem linksP768L15018S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15018S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15018S2O0.localLedger at h
  simp at h
theorem linksP768L15018S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15018S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15018S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L15025S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15025S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15025S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L15025S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15025S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15025S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L15025S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15025S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15025S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L15025S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15025S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15025S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L15037S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15037S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15037S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L15037S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15037S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15037S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L15037S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15037S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15037S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L15037S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15037S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15037S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L15037S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15037S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15037S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L15048S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15048S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15048S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L15048S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L15048S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L15048S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0022
