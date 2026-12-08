import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0001
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,398,0,0),[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-11357248877321015,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10557717990002496),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,398,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-11488697781516884,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-8795408294920654),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,398,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-11488697781516884,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10279599456022127),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,538,1,0),[(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11150162557815414,-10763603109415486),(-21757574346970227,-19037877553598949),(-15292152678721614,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2296711150321267)]),((768,538,2,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11469379140555315,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10266635574278763),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((768,741,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-3723922048361309,-2152720621883098),(-21757574346970227,-16318180760227671),(-4305441243766195,-1567847145475745),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((768,741,2,0),[(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11507593444401450,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((768,1027,0,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(-12228990120776821,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-9104706870417175),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((768,1027,1,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-23117422743655867),(-12228990120776821,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-9238003331324177),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((768,1034,0,0),[(68384298269608258,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-9043291462442709),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((768,1034,1,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9526013211238132),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]),((768,1092,0,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12632955081016610,-8610882487532389),(-7479166181771017,-6799241983428197),(-5381801554707744,-4305441243766195)]),((768,1092,3,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-11869169804372487,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]),((768,1092,4,0),[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12555657458740244,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]),((768,1092,5,0),[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(-8148859282624360,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5721272806555765),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L398S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L398S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L398S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L398S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L398S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L398S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L398S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L398S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L398S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L538S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L538S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L538S0O0.localLedger at h
  simp at h
theorem linksP768L538S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L538S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L538S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L538S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L538S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L538S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L741S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L741S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L741S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L741S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L741S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L741S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L1027S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1027S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1027S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L1027S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1027S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1027S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L1034S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1034S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1034S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L1034S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1034S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1034S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L1092S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1092S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1092S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L1092S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1092S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1092S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L1092S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1092S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1092S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L1092S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1092S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1092S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0001
