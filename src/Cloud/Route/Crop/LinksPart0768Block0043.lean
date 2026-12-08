import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0043
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0043
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23227,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8674540327833315),(-11301783264886261,-10763603109415486),(-13110554255451877,-10878787173485114),(-14331413100869564,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23227,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8393886087118751),(-11839963420357035,-11301783264886261),(-13392941481303054,-10878787173485114),(-14831055413896973,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-158055450218433)]),((768,23227,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8253787389334569),(-12378143575827809,-11839963420357035),(-13538666436029717,-10878787173485114),(-15218407495831318,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-587735604042538)]),((768,23227,7,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12712549899390905,-10763603109415486),(-14871884687830744,-10878787173485114),(-12916323731298583,-11120147687594854),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-15010828302382498,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-15484281282856823,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,3,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-15738903997149245,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,7,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10652754030203179),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,8,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-10652754030203179),(-2719696793371279,0),(-2152720621883098,0)]),((768,23239,10,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-2719696793371279,-1457882933518225),(-12893627030328516,-11992350820228443),(-6903428797639741,-5439393586742557),(-16362792337272492,-15594729721846277),(-2719696793371279,0),(-2152720621883098,-1290276249210064)]),((768,23254,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-19037877553598949,-16318180760227671),(-10708678649511956,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23227S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23227S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23227S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23227S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S3O0.localLedger at h
  simp at h
theorem linksP768L23227S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S4O0.localLedger at h
  simp at h
theorem linksP768L23227S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S6O0.localLedger at h
  simp at h
theorem linksP768L23227S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23227S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23227S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23227S9O0.localLedger at h
  simp at h
theorem linksP768L23239S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S0O0.localLedger at h
  simp at h
theorem linksP768L23239S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23239S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23239S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23239S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23239S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23239S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23239S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23239S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23254S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23254S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23254S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0043
