import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0019
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0019
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,14838,5,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-16888802685686201,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,6,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21011444622017277,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15375526197327259,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-12718165347694)]),((768,14838,8,0),[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16649311345565803,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,9,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12646485335449112,-10763603109415486),(-21345639816829843,-16318180760227671),(-17163558291752820,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-73691139694767)]),((768,14838,16,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14838,17,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10708440859451630),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14855,0,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8836290170898073),(-11301783264886261,-10763603109415486),(-12947149970028009,-10878787173485114),(-14197298786270232,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,14855,1,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8632813936853772),(-11839963420357035,-11301783264886261),(-13156163109598184,-10878787173485114),(-14633977894203240,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-247298059858466)]),((768,14855,2,0),[(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-10878787173485114,-8552325604313406),(-12378143575827809,-11839963420357035),(-13238468734660186,-10878787173485114),(-15011101400663902,-13060265981148747),(-5439393586742557,-2719696793371279),(-2152720621883098,-711844001133763)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L14838S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S4O0.localLedger at h
  simp at h
theorem linksP768L14838S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L14838S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L14838S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L14838S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L14838S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S10O0.localLedger at h
  simp at h
theorem linksP768L14838S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S11O0.localLedger at h
  simp at h
theorem linksP768L14838S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S16O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L14838S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14838S17O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14838S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L14855S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L14855S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L14855S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L14855S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S3O0.localLedger at h
  simp at h
theorem linksP768L14855S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S4O0.localLedger at h
  simp at h
theorem linksP768L14855S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S5O0.localLedger at h
  simp at h
theorem linksP768L14855S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L14855S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L14855S7O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0019
