import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0007
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,1944,9,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-15237987705859244,-12916323731298583),(-5439393586742557,-931884834895503),(-16049237319696150,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,0)]),((784,2063,1,0),[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6754371899764763),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,2203,6,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10606893695053681,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5137998288160115),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2203,7,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10606893695053681,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4970950050205748),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2203,8,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-10675934237629241,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4991446112253896),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2207,2,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-16123120853166999,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2207,3,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-13633965486448638,-12916323731298583),(-2719696793371279,-1306853098718489),(-14409129377767290,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2232,3,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4763110008266510),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((784,2232,4,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4688886362951802),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((784,2232,5,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-12185493274711766,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-6364009972127453),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((784,2232,6,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-12258938698010865,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-6289786326812745),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((784,2233,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2233,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2233,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2233,4,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((784,2233,5,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-17098840484243595,-12916323731298583),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L1944S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1944S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1944S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L2063S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2063S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2063S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L2203S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2203S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2203S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L2203S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2203S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2203S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L2203S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2203S8O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2203S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L2207S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2207S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2207S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L2207S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2207S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2207S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L2232S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2232S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2232S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L2232S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2232S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2232S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L2232S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2232S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2232S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L2232S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2232S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2232S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L2233S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L2233S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L2233S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L2233S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L2233S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L2233S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L2233S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0007
