import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0042
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23206,2,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-11852697438375417,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,23206,4,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-8770843140537184),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,23206,7,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-12887811261913715,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,23206,9,0),[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-12454803488396939,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,23206,12,0),[(58951981266903670,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-2719696793371279,0),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-12721347411046996,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]),((768,23213,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-15820582000567176,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-16236678577339191,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,2,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12837963980086098,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10702305875895241),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,3,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10482419965960683),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,4,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16845436984442295,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,5,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-20884261527388454,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15314775160369822,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-96877832304292)]),((768,23213,7,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16605887998246667,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,8,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12643088540466164,-10763603109415486),(-21336995067273113,-16318180760227671),(-17156953492683303,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-7265567206844)]),((768,23213,14,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)]),((768,23213,15,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10508122189178071),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23206S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23206S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23206S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23206S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23206S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23206S12O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23206S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23213S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23213S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23213S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23213S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23213S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23213S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23213S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23213S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L23213S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S9O0.localLedger at h
  simp at h
theorem linksP768L23213S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L23213S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23213S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23213S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0042
