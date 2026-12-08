import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0005
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,1705,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4922383231824185),(0,5439393586742556),(-4305441243766195,-233932096740371)]),((784,1705,4,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-9687242798473938,-9149062643003164),(-10878787173485114,-5439393586742557),(-8610882487532389,-5456458986738559),(0,5439393586742556),(-4305441243766195,-279315410617339)]),((784,1705,5,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-10878787173485114,-5439393586742557),(-8610882487532389,-5990193909233133),(0,5439393586742556),(-4305441243766195,-322630671545418)]),((784,1788,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1788,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1788,3,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-10878787173485114,-8159090380113836),(-16770738479582877,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1788,4,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-14599744772427702,-12916323731298583),(-8159090380113836,-5439393586742557),(-14947241799099669,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1788,5,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1788,6,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-16429952897219602,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1810,5,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8179676874442501,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1811,3,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4639605453813323),(0,1359848396685639),(-2152720621883098,0)]),((784,1811,4,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12355211246525238,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-6232911267838609),(0,1359848396685639),(-2152720621883098,0)]),((784,1812,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1812,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1812,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-16525777247499060,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,1812,4,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-15436590684818760,-12916323731298583),(-10878787173485114,-8159090380113836),(-16427408543574123,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L1705S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L1705S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L1705S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1705S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1705S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L1788S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L1788S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L1788S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L1788S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L1788S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L1788S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1788S6O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1788S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L1810S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1810S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1810S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L1811S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1811S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1811S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L1811S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1811S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1811S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L1812S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L1812S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L1812S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L1812S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L1812S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L1812S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0005
