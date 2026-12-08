import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0029
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,17281,10,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,17281,11,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,17304,5,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-9483050311944898),(-16318180760227671,-10878787173485114),(-16938476308712187,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,17314,2,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12857211284029569,-10763603109415486),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,17314,3,0),[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10825503464997827),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,17316,1,0),[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-12762161552886019,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]),((768,17629,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-10012872507083214,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-6339624241153138),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,17629,5,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-9889914869768775,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-6461823112002358),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,17953,0,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-12522663007006217,-10763603109415486),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18013,4,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6258087470619521,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,-1308813785852261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18015,0,0),[(60131020892241743,61310060517579817),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4325220332753665),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,18015,4,0),[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6538418893312796,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,-912557547022650),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18015,7,0),[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8212514961197466,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18015,9,0),[(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5653006162540172),(-16318180760227671,-10878787173485114),(-15217199089979302,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18107,1,0),[(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(8842797190035550,9727076909039105),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-6542744510682891),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,18131,1,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12063101289510524,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L17281S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17281S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17281S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L17281S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17281S11O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17281S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L17304S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17304S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17304S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L17314S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17314S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17314S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L17314S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17314S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17314S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L17316S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17316S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17316S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L17629S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17629S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17629S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L17629S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17629S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17629S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L17953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L17953S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L17953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L18013S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18013S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18013S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L18015S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18015S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18015S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L18015S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18015S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18015S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L18015S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18015S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18015S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L18015S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18015S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18015S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L18107S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18107S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18107S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L18131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0029
