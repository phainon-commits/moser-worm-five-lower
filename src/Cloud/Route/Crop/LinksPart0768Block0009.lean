import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0009
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,6283,0,0),[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-12388305137739037,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6283,1,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-11727698409421883,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-9022423583209325),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6513,0,0),[(70152857707615368,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,11495636347046215),(-20397725950284588,-19037877553598949),(-7369678901014034,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-7610946460827466),(-6119317785085377,-5439393586742557),(-4305441243766195,-2829958963480145)]),((768,6516,1,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-8610882487532389,-4426699763013219),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6545,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-3370137276033592,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2386030141010980),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6545,3,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-8610882487532389,-5121137531731180),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,6553,0,0),[(68384298269608258,70742377520284405),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-8610882487532389,-4695577631134164),(-21757574346970227,-16318180760227671),(-15050687681100518,-12916323731298583),(-7479166181771017,-6799241983428197),(-4305441243766195,-2152720621883098)]),((768,6553,2,0),[(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-12028450954265506,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]),((768,6553,3,0),[(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,-84656143779519),(-16318180760227671,-10878787173485114),(-11615952213163805,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]),((768,6643,0,0),[(67205258644270184,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8535466289036353,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6643,1,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7661595023100786,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-7277055349061740),(-5779355685913967,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6643,2,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8487139422442936,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6643,3,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-7616660628034674,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6840147097979691),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6695,0,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,12379916066049770),(-19037877553598949,-17678029156913310),(-7534522176590841,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6785676600918600),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647)]),((768,6870,5,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-3620069761530085,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-6799241983428197),(-2152720621883098,0)]),((768,6941,0,0),[(66026219018932111,68384298269608258),(367860363105478894,374934600857507334),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11379938372531678,-8610882487532389),(-8159090380113836,-6799241983428197),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L6283S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6283S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6283S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L6283S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6283S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6283S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L6513S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6513S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6513S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L6516S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6516S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6516S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L6545S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6545S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6545S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L6545S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6545S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6545S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L6553S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6553S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6553S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L6553S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6553S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6553S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L6553S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6553S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6553S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L6643S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6643S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6643S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L6643S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6643S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6643S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L6643S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6643S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6643S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L6643S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6643S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6643S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L6695S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6695S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6695S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L6870S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6870S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6870S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L6941S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L6941S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L6941S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0009
