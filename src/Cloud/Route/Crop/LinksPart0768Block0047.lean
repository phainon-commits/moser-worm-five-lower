import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0047
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0047
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23333,13,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4423359172953620),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,14,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4785337614299390),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,15,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4785336893723450),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,16,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4783975005196133),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,17,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4567991013978728),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,18,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854893526635937),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,19,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5854892806059997),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,20,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-6174497058655822),(-2719696793371279,0),(-2152720621883098,0)]),((768,23333,21,0),[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5999524647085104),(-2719696793371279,0),(-2152720621883098,0)]),((768,23343,0,0),[(57772941641565597,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-14837098163732994,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23343,4,0),[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16269691043471728,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23349,0,0),[(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8564150255495030),(-9687242798473938,-9149062643003164),(-13199202389941098,-10878787173485114),(-14401705283853562,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]),((768,23349,1,0),[(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8187975026971908),(-10225422953944712,-9687242798473938),(-13579066246703021,-10878787173485114),(-14961189987577590,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23333S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23333S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S14O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23333S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23333S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23333S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23333S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S18O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23333S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S19O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23333S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S20O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23333S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23333S21O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23333S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L23343S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23343S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23343S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L23343S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23343S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23343S1O0.localLedger at h
  simp at h
theorem linksP768L23343S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23343S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23343S2O0.localLedger at h
  simp at h
theorem linksP768L23343S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23343S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23343S3O0.localLedger at h
  simp at h
theorem linksP768L23343S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23343S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23343S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L23349S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23349S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23349S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L23349S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23349S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23349S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0047
