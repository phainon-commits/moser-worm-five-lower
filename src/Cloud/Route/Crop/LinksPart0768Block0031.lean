import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0031
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,18906,1,0),[(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-11476195788951303,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18906,7,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-187239496379734),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18913,1,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-7808869216099264,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18913,3,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8539566366137111,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18913,4,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-511729253851331),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18913,5,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-898784458498240),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18918,0,0),[(58951981266903670,61310060517579817),(374934600857507334,382008838609535774),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-10044618921288504,-8610882487532389),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]),((768,18918,1,0),[(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-11699832296655536,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18918,2,0),[(56593902016227524,61310060517579817),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-9246558008888360,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((768,18925,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-466253706253995),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18925,1,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(-4033457693342215,-2152720621883098),(-21757574346970227,-19037877553598949),(-4305441243766195,-1918954257609012),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18925,6,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4496456558073516),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((768,18930,4,0),[(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-12352377221351726,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L18906S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18906S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18906S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L18906S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18906S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18906S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L18913S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18913S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18913S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L18913S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18913S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18913S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L18913S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18913S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18913S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L18913S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18913S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18913S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L18918S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L18918S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L18918S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L18918S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S3O0.localLedger at h
  simp at h
theorem linksP768L18918S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S4O0.localLedger at h
  simp at h
theorem linksP768L18918S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18918S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18918S5O0.localLedger at h
  simp at h
theorem linksP768L18925S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18925S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18925S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L18925S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18925S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18925S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L18925S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18925S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18925S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L18930S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18930S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18930S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0031
