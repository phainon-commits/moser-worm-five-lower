import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0001
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,413,15,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-15064321698468434,-12916323731298583),(-5439393586742557,-1324346520823077),(-15834703127270789,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,413,16,0),[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-2719696793371279,0),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-16742638900211846,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,422,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12479453670741374,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,2,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10720624357451564,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4945069124155146),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,4,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-9124627912864902,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-6759949157543298),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,5,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4656508724222740),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,6,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4330308319468683),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,7,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-9996993175085076,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-5641792559755990),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,8,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4468388684043862),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,9,0),[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4581816704546786),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,11,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-8993416798729358,-8610882487532389),(-5439393586742557,-649045087353768),(-8610882487532389,-6823926933561753),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,428,12,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10057644051986800,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-5410200173094030),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,874,5,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4180659828746655,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L413S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S15O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L413S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L413S16O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L413S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L422S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L422S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L422S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S0O0.localLedger at h
  simp at h
theorem linksP784L428S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S1O0.localLedger at h
  simp at h
theorem linksP784L428S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L428S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S3O0.localLedger at h
  simp at h
theorem linksP784L428S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L428S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L428S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L428S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L428S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L428S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L428S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S11O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L428S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L428S12O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L428S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L874S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L874S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L874S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0001
