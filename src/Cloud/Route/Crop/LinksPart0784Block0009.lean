import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0784Block0009
import Cloud.Route.Crop.Target0784
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0784Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((784,4165,0,0),[(68384298269608258,70742377520284405),(353711887601422013,357249006477436233),(10611356628042660,11495636347046215),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-13556613820976743,-10878787173485114),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]),((784,4353,0,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-8610882487532389,-5616848382427880),(-13598483966856393,-10878787173485114),(-12366604272718575,-8610882487532389),(0,679924198342819),(-4305441243766195,0)]),((784,4353,1,0),[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-8610882487532389,-4367816458893245),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(0,679924198342819),(-4305441243766195,0)]),((784,4353,3,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-8610882487532389,-6429775497053989),(-16318180760227671,-10878787173485114),(-15636843782681745,-12916323731298583),(0,1359848396685639),(-4305441243766195,-718368816273897)]),((784,4372,3,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-12916323731298583,-8610882487532389),(-13598483966856393,-10878787173485114),(-16825483516077252,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((784,4455,0,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-10299132108037989,-8610882487532389),(-16318180760227671,-13598483966856393),(-12148822444529924,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]),((784,4455,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10132266175796538,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-7423026020184073),(0,1359848396685639),(-1076360310941549,0)]),((784,4545,0,0),[(69563337894946331,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-6479425341073943),(-10878787173485114,-8159090380113836),(-11284714982586496,-8610882487532389),(0,679924198342819),(-1076360310941549,0)]),((784,4545,1,0),[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-4429544596825836),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]),((784,4848,1,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2215499359536761)]),((784,4848,3,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-8159090380113836,-5489591068477198),(-12409017372569299,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3042334310388130)]),((784,4848,4,0),[(68384298269608258,70742377520284405),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-10878787173485114,-8159090380113836),(-15069044353181680,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2344356352075085)]),((784,5118,3,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2334916086680176)]),((784,5118,5,0),[(66026219018932111,68384298269608258),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-14728713454236785,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2968406821784918)]),((784,5356,0,0),[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-5275104434063902),(-8159090380113836,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,0)]),((784,5356,4,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-6051587699929388),(-5439393586742557,0),(-12185431305180894,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0784.rows batchQueries = true := by native_decide
theorem linksP784L4165S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4165S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4165S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP784L4353S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4353S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4353S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP784L4353S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4353S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4353S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP784L4353S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4353S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4353S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP784L4372S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4372S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4372S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP784L4455S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4455S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4455S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP784L4455S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4455S2O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4455S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP784L4545S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4545S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4545S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP784L4545S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4545S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4545S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP784L4848S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4848S1O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4848S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP784L4848S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4848S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4848S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP784L4848S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L4848S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L4848S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP784L5118S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5118S3O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5118S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP784L5118S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5118S5O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5118S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP784L5356S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5356S0O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5356S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP784L5356S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P784L5356S4O0.localLedger k = some b → Target0784.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P784L5356S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0784Block0009
