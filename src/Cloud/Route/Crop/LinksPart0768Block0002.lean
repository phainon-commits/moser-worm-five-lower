import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0002
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,1527,0,0),[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12889194767719244,-8610882487532389),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1527,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-5180160627583587),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1729,0,0),[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-27196967933712784,-21757574346970227),(-12372951826177376,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]),((768,1729,1,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-27196967933712784,-21757574346970227),(-12372951826177376,-8610882487532389),(-21757574346970227,-10878787173485114),(-16924651338720070,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]),((768,1916,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-9148772250899190,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-7394500580432278),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,1916,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-9265996265456032,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7072314504242074),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1933,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-14958332363542032,-13598483966856393),(-10607351981351762,-8610882487532389),(-5779355685913967,-5439393586742557),(-2421810699618486,-2152720621883098)]),((768,1937,0,0),[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-10318846345190826,-8610882487532389),(-13598483966856393,-12238635570170754),(-10585754879266714,-8610882487532389),(-5779355685913967,-5439393586742557),(-2421810699618486,-2152720621883098)]),((768,1969,3,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-9753966689401178,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-5975473263347125),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1969,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12218762986455018,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1969,5,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12791429185856404,-8610882487532389),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((768,1985,0,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-11549069795529681,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((768,1985,2,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4753021945101200),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L1527S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1527S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1527S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L1527S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1527S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1527S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L1729S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1729S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1729S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L1729S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1729S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1729S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L1729S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1729S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1729S2O0.localLedger at h
  simp at h
theorem linksP768L1729S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1729S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1729S3O0.localLedger at h
  simp at h
theorem linksP768L1729S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1729S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1729S4O0.localLedger at h
  simp at h
theorem linksP768L1916S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1916S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1916S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L1916S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1916S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1916S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L1933S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1933S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1933S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L1937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1937S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L1969S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1969S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1969S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L1969S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1969S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1969S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L1969S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1969S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1969S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L1985S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1985S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1985S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L1985S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L1985S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L1985S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0002
