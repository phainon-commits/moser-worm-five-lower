import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0037
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,20601,0,0),[(64847179393594037,66026219018932111),(346637649849393573,350174768725407793),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7253371459053354),(-10878787173485114,-8159090380113836),(-10761489660182354,-8610882487532389),(-2719696793371279,-1359848396685640),(-2421810699618486,-2152720621883098)]),((768,21726,0,0),[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-5381801554707744,-5112711476972357),(-4079545190056918,-2719696793371279),(-6458161865649292,-4313376226021650),(-2719696793371279,-1359848396685640),(-2287265660750792,-2152720621883098)]),((768,21780,3,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-12384545172482137),(-14082895105944035,-12916323731298583),(-20574750381989521,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,21780,9,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14038488893042220),(-13874498779378824,-12916323731298583),(-18864587326561046,-16318180760227671),(-16736072291667170,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,21780,13,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-15547661701420703,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5902211586912823),(-15945471501977773,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,21780,15,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12864009918027047,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((768,21928,1,0),[(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9241452007774832),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,21964,3,0),[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16174103762676655,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,21964,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-5778387817318048),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,21964,5,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10762082694181286,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5853073351810539),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,21964,6,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-5583894282946515),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,21964,7,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-8610882487532389,-5658346350834323),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,22240,0,0),[(63668139768255964,66026219018932111),(367860363105478894,371397481981493114),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-16368796176007732,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,22240,1,0),[(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8832191534949195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((768,22439,0,0),[(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,7958517471031995),(-1359848396685640,0),(-11421818246186521,-10763603109415486),(-5439393586742557,-2719696793371279),(-10763603109415486,-8920382824292215),(-2039772595028460,-1359848396685640),(-4305441243766195,-2152720621883098)]),((768,22570,4,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12638222491140783,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L20601S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L20601S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L20601S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L21726S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21726S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21726S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L21780S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21780S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21780S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L21780S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21780S9O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21780S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L21780S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21780S13O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21780S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L21780S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21780S15O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21780S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L21928S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21928S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21928S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L21964S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21964S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21964S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L21964S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21964S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21964S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L21964S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21964S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21964S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L21964S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21964S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21964S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L21964S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L21964S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L21964S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L22240S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L22240S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L22240S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L22240S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L22240S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L22240S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L22439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L22439S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L22439S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L22570S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L22570S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L22570S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0037
