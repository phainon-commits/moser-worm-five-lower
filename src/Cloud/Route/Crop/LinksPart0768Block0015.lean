import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0015
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,12483,4,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-16318180760227671,-13598483966856393),(-10763603109415486,-8778056826276321),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((768,12500,0,0),[(64847179393594037,66026219018932111),(350174768725407793,353711887601422013),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12812606912744151,-10763603109415486),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]),((768,12502,0,0),[(63668139768255964,66026219018932111),(351943328163414903,353711887601422013),(3537118876014220,7074237752028440),(-19377839652770359,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-14958332363542032),(-12859490465728989,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,12648,0,0),[(60720540704910780,61310060517579817),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12316299425168817,-10763603109415486),(-19037877553598949,-16318180760227671),(-10763603109415486,-9086834425367948),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]),((768,12648,3,0),[(58951981266903670,61310060517579817),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11113733841149538),(-13598483966856393,-10878787173485114),(-12905922938175149,-10763603109415486),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((768,12661,1,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-11715799538918400,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12661,3,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12319165155683705,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12661,7,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5651880622921300),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12661,8,0),[(56593902016227524,61310060517579817),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10698656879333161,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-5878034822961218),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12661,9,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-5302943164944515),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12661,10,0),[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5422630828641513),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,12669,2,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12740272617545117,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]),((768,12670,0,0),[(62489100142917890,63668139768255964),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12906569294793669,-11839963420357035),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,12670,2,0),[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12812450547765089,-11839963420357035),(-16318180760227671,-13598483966856393),(-10763603109415486,-8915057047516872),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((768,12683,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-12649452667171594,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L12483S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12483S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12483S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L12500S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12500S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12500S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L12502S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12502S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12502S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L12648S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12648S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12648S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L12648S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12648S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12648S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L12661S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L12661S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L12661S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S6O0.localLedger at h
  simp at h
theorem linksP768L12661S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L12661S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L12661S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L12661S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12661S10O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12661S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L12669S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12669S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12669S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L12670S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12670S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12670S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L12670S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12670S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12670S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L12683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L12683S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L12683S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0015
