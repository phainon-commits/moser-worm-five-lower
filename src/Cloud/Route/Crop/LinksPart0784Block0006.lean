import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0006
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,1812,5,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-15295300154429191,-12916323731298583),(-8159090380113836,-5439393586742557),(-15605116103450905,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1812,6,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1812,7,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1853,0,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-6737160222852863),(0,679924198342819),(-2152720621883098,-1076360310941549)]),((784,1853,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-4929416773578227),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,1853,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4862663339037431),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,1853,3,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-6276263998715588),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,1864,0,0),[(64847179393594037,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4641050929149724),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]),((784,1864,1,0),[(64847179393594037,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4639859817120277),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,679924198342819),(-2152720621883098,0)]),((784,1864,3,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4546517850955426),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]),((784,1872,7,0),[(61310060517579817,63668139768255964),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-12916323731298583,-8760066927348812),(-8159090380113836,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1872,9,0),[(61310060517579817,63668139768255964),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-12916323731298583,-8773349303657823),(-5439393586742557,-2719696793371279),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1899,0,0),[(62489100142917890,63668139768255964),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-8159090380113836,-5439393586742557),(-12680541195543318,-10763603109415486),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]),((784,1940,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-1063081537512239),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((784,1944,0,0),[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-16459923812307798,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,0)]),((784,1944,1,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-16459923812307798,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L1812S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L1812S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L1812S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L1853S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1853S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1853S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L1853S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1853S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1853S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L1853S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1853S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1853S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L1853S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1853S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1853S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L1864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1864S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L1864S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1864S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1864S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L1864S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1864S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1864S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L1872S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1872S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1872S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L1872S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1872S9O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1872S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L1899S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1899S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1899S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L1940S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1940S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1940S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L1944S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1944S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1944S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L1944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1944S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1944S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0006
