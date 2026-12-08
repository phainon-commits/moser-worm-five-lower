import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0003
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,1596,1,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]),((784,1596,2,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]),((784,1607,0,0),[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-15417890298014037,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-4305441243766195,0)]),((784,1607,1,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-15996879551292252,-12916323731298583),(-10878787173485114,-5703042235264169),(-16129596669143188,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]),((784,1607,2,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-16251605307944148,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]),((784,1619,2,0),[(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12809544464997539,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((784,1637,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-12078244913473535,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1637,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5153738549001760),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1637,5,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4993550914575744),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1637,6,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-8610882487532389,-5245201253114102),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1637,7,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-10749223295949277,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-5336803028382937),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1655,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-8249811251295556),(-13454503886769358,-12916323731298583),(-12999746969644113,-10878787173485114),(-12916323731298583,-10378618119445286),(0,2309689443583439),(-5777108795023875,-4305441243766195)]),((784,1655,1,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-14648064433261715,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((784,1673,0,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-14530864197710906,-13992684042240132),(-10878787173485114,-5439393586742557),(-15862080689549559,-12916323731298583),(0,3973118825822675),(-7062516833180738,-4305441243766195)]),((784,1673,1,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-13992684042240132,-13454503886769358),(-10878787173485114,-6171604666831140),(-15964143065744881,-12916323731298583),(0,4125135129084789),(-6976395037938487,-4305441243766195)]),((784,1673,2,0),[(57772941641565597,58951981266903670),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-14498536278721730,-13992684042240132),(-10878787173485114,-6375877857865500),(-15878120709982402,-12916323731298583),(0,3536725065962056),(-6631728433560330,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L1596S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1596S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1596S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L1596S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1596S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1596S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L1607S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1607S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1607S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L1607S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1607S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1607S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L1607S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1607S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1607S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L1619S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1619S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1619S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L1637S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1637S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1637S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L1637S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1637S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1637S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L1637S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1637S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1637S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L1637S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1637S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1637S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L1637S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1637S7O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1637S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L1655S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1655S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1655S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L1655S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1655S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1655S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L1673S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L1673S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L1673S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1673S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1673S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0003
