import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0018
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,14826,33,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16652763624896160,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,34,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16908442703517178,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,37,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9533045311840294),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14826,38,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9533045311840294),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14833,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-11655552905119229,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14833,4,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12879285407387148,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14833,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199289421666268,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14835,0,0),[(60131020892241743,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-10830521555846629,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14835,2,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12368354551677756,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-15820582000567176,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-16236678577339191,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-16642181967211690,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-148953134939562)]),((768,14838,3,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12736635150198083,-12378143575827809),(-19037877553598949,-16318180760227671),(-16261239408267019,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-611578020757807)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L14826S33O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S33O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S33O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L14826S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S34O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L14826S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S37O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L14826S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14826S38O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14826S38O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L14833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S0O0.localLedger at h
  simp at h
theorem linksP768L14833S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S1O0.localLedger at h
  simp at h
theorem linksP768L14833S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S2O0.localLedger at h
  simp at h
theorem linksP768L14833S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L14833S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L14833S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14833S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14833S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L14835S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14835S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14835S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L14835S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14835S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14835S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L14838S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L14838S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L14838S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L14838S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0018
