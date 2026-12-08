import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0030
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,18131,3,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12842138276508715,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18131,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-7655315203780380,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-5788886608769374),(-4079545190056918,-2719696793371279),(-4305441243766195,-2365201172878377)]),((768,18131,5,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4561611034602610),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18131,7,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5021778035888222),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18131,8,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-5187466547043093),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18152,0,0),[(63668139768255964,66026219018932111),(374934600857507334,382008838609535774),(10611356628042660,12379916066049770),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-14933554459112164,-12916323731298583),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]),((768,18424,0,0),[(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10666473796108001,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1614540466412324)]),((768,18450,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(-21077650148627408,-20397725950284588),(-9468070979296295,-8610882487532389),(-17678029156913310,-16318180760227671),(-8610882487532389,-7620440769417903),(-4079545190056918,-2719696793371279),(-2152720621883098,-1193613148536005)]),((768,18652,2,0),[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12632000317895608,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,18652,4,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4438177817167520),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((768,18706,0,0),[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-19037877553598949,-16318180760227671),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-6458161865649292,-4321872536934662),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,18873,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(-10878787173485114,-8159090380113836),(-6368498439660077,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]),((768,18906,0,0),[(64847179393594037,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-11423576451481047,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L18131S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L18131S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L18131S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L18131S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L18131S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18131S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18131S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L18152S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18152S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18152S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L18152S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18152S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18152S1O0.localLedger at h
  simp at h
theorem linksP768L18152S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18152S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18152S2O0.localLedger at h
  simp at h
theorem linksP768L18152S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18152S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18152S3O0.localLedger at h
  simp at h
theorem linksP768L18424S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18424S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18424S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L18450S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18450S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18450S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L18652S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18652S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18652S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L18652S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18652S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18652S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L18706S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18706S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18706S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L18873S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18873S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18873S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L18906S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L18906S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L18906S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0030
