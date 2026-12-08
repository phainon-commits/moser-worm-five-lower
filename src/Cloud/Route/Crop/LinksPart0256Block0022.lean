import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0022
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,8994,4,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-14273644527729357,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8994,5,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-14273644527729357,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((256,8999,0,0),[(58951981266903670,61310060517579817),(152096111668611465,155633230544625685),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-14594437010050868,-12916323731298583),(-2719696793371279,-1359848396685640),(-2421810699618486,-2152720621883098)]),((256,9002,1,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(6189958033024885,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-14249742303211036,-12916323731298583),(-2719696793371279,-1359848396685640),(-2421810699618486,-2152720621883098)]),((256,9002,2,0),[(58951981266903670,61310060517579817),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-14606766064390757,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]),((256,9007,1,0),[(58951981266903670,61310060517579817),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-14482650461540128,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]),((256,9008,0,0),[(60131020892241743,61310060517579817),(155633230544625685,159170349420639905),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-12238635570170754,-10878787173485114),(-14471982334742813,-12916323731298583),(-2719696793371279,0),(-2421810699618486,-2152720621883098)]),((256,9008,1,0),[(58951981266903670,61310060517579817),(159170349420639905,162707468296654125),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-13841694559693057,-12916323731298583),(-2719696793371279,0),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L8994S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8994S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8994S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L8994S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8994S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8994S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L8994S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8994S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8994S6O0.localLedger at h
  simp at h
theorem linksP256L8994S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8994S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8994S7O0.localLedger at h
  simp at h
theorem linksP256L8999S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L8999S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L8999S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L9002S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9002S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9002S0O0.localLedger at h
  simp at h
theorem linksP256L9002S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9002S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9002S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L9002S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9002S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9002S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L9002S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9002S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9002S3O0.localLedger at h
  simp at h
theorem linksP256L9002S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9002S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9002S4O0.localLedger at h
  simp at h
theorem linksP256L9007S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9007S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9007S0O0.localLedger at h
  simp at h
theorem linksP256L9007S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9007S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9007S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L9007S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9007S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9007S2O0.localLedger at h
  simp at h
theorem linksP256L9007S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9007S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9007S3O0.localLedger at h
  simp at h
theorem linksP256L9008S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9008S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9008S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L9008S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L9008S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L9008S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0022
