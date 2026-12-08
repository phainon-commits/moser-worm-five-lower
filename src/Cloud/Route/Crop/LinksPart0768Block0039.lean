import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0039
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23159,26,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9338644011189129),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,27,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9338644011189129),(-2719696793371279,0),(-2152720621883098,0)]),((768,23167,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-15936964382425655,-13598483966856393),(-11301783264886261,-10763603109415486),(-10878787173485114,-8587781543459769),(-9938823241146078,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23167,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-14287753404641983,-13598483966856393),(-11828218753104793,-11318837135667216),(-10878787173485114,-10161674321075296),(-10067983596155303,-9638284707356747),(-2719696793371279,0),(-2152720621883098,-899779573871904)]),((768,23167,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12879263790108936,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23167,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-12199256275173010,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23180,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11301783264886261,-10763603109415486),(-13598483966856393,-10878787173485114),(-12101232727123515,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23180,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-11839963420357035,-11301783264886261),(-13598483966856393,-10878787173485114),(-12504547007289142,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23180,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-12378143575827809,-11839963420357035),(-13598483966856393,-10878787173485114),(-12765115914241574,-8816881457943957),(-2719696793371279,0),(-2152720621883098,-199805620204008)]),((768,23180,3,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12724423549736475,-10763603109415486),(-15995264020033921,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23180,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12905123098881328,-10763603109415486),(-16163605691801269,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23180,9,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-12746447953354168,-10763603109415486),(-15500984953730755,-10878787173485114),(-12916323731298583,-9753219452151004),(-2719696793371279,0),(-2152720621883098,-9025934229190)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23159S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S26O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23159S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S27O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23167S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23167S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23167S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S2O0.localLedger at h
  simp at h
theorem linksP768L23167S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23167S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23167S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23167S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23167S6O0.localLedger at h
  simp at h
theorem linksP768L23180S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23180S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23180S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23180S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23180S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23180S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S6O0.localLedger at h
  simp at h
theorem linksP768L23180S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S7O0.localLedger at h
  simp at h
theorem linksP768L23180S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23180S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23180S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0039
