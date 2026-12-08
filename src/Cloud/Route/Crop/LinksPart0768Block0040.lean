import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0040
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23180,10,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9827894898580329),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-8159090380113836,-5439393586742557),(-10747488869660784,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-8159090380113836,-5439393586742557),(-11075896398520223,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-8159090380113836,-5439393586742557),(-11350265055306859,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-10878787173485114,-8159090380113836),(-12393056615489898,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-10878787173485114,-8159090380113836),(-12737486150383671,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,10,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12217361466250980,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,11,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-5439393586742557,-929788679484939),(-11367909077782986,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-6485904039353)]),((768,23199,12,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12643004953657080,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,22,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,23,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,26,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12916323731298583,-9480249433264644),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,27,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-9800763773273170,-5439393586742557),(-12916323731298583,-10882055705950673),(-2719696793371279,0),(-2152720621883098,0)]),((768,23199,30,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-9623533797281243),(-2719696793371279,0),(-2152720621883098,0)]),((768,23201,0,0),[(58951981266903670,61310060517579817),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(-8159090380113836,-6326099030752219),(-12378143575827809,-11839963420357035),(-10224117270340744,-8159090380113836),(-10763603109415486,-9235019426355066),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23180S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23199S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23199S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23199S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23199S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23199S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23199S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S9O0.localLedger at h
  simp at h
theorem linksP768L23199S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23199S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23199S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23199S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23199S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23199S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23199S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L23199S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23199S30O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23199S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L23201S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23201S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23201S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0040
