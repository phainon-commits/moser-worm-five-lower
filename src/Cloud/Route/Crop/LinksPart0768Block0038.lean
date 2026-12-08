import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0038
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23156,1,0),[(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4305441243766195,-813476193492677),(-5439393586742557,0),(-11851416974929363,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,23159,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-12057808659228439,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-12506610016206448,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-12898568740127638,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-79171840297292)]),((768,23159,7,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12235814695508153,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,9,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12852430983241093,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,10,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12661321994061521,-10763603109415486),(-21474466545178672,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,17,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9498078643757449),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,18,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9306798157504067),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,19,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15736900075459050,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,21,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9212442340991102),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,22,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-21532064341821008,-16318180760227671),(-12916323731298583,-10494920517374382),(-2719696793371279,0),(-2152720621883098,0)]),((768,23159,24,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-16652746331073591,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23156S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23156S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23156S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23156S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23156S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23156S2O0.localLedger at h
  simp at h
theorem linksP768L23156S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23156S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23156S3O0.localLedger at h
  simp at h
theorem linksP768L23159S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23159S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23159S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23159S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23159S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23159S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23159S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23159S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23159S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23159S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23159S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S22O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23159S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S23O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S23O0.localLedger at h
  simp at h
theorem linksP768L23159S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23159S24O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23159S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0038
