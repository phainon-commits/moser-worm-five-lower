import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0053
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0053
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,23568,3,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4770451235947094),(-2719696793371279,0),(-2152720621883098,0)]),((768,23568,4,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-8610882487532389,-4560441539851375),(-2719696793371279,0),(-2152720621883098,0)]),((768,23568,5,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-8610882487532389,-4957040052252667),(-2719696793371279,0),(-2152720621883098,0)]),((768,23568,6,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-5279615239450676),(-2719696793371279,0),(-2152720621883098,0)]),((768,23568,7,0),[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-5024918305836395),(-2719696793371279,0),(-2152720621883098,0)]),((768,23578,0,0),[(57772941641565597,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3767261088295421),(-10878787173485114,-8159090380113836),(-11618487199322059,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]),((768,23680,0,0),[(63668139768255964,66026219018932111),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-301609309636733)]),((768,23680,1,0),[(63668139768255964,66026219018932111),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-64442547499999)]),((768,23831,3,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-2152720621883098,-53210209741367)]),((768,24098,0,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-19037877553598949,-16318180760227671),(-4305441243766195,-459776449125926),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((768,24098,1,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-2152720621883098,-1614540466412324),(-21757574346970227,-19037877553598949),(-4305441243766195,-1090493687436147),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]),((768,24098,6,0),[(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-254227118101153),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]),((768,24228,2,0),[(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7513864705532047,-6458161865649292),(-10878787173485114,-9518938776799475),(-6458161865649292,-4767197835576282),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]),((768,24377,6,0),[(64847179393594037,66026219018932111),(339563412097365133,340005551956866910),(3537118876014220,5305678314021330),(-2039772595028460,-1869791545442755),(-5381801554707744,-5112711476972357),(-5439393586742557,-4759469388399738),(-6727251943384680,-6458161865649292),(-1359848396685640,-679924198342820),(-1076360310941549,-19517519921113)]),((768,24377,7,0),[(64847179393594037,66026219018932111),(339563412097365133,340005551956866910),(3537118876014220,5305678314021330),(-2039772595028460,-1869791545442755),(-5381801554707744,-5112711476972357),(-4759469388399738,-4079545190056918),(-6727251943384680,-6458161865649292),(-1359848396685640,-679924198342820),(-1076360310941549,-19499505522603)]),((768,24377,8,0),[(64847179393594037,66026219018932111),(339563412097365133,340005551956866910),(3537118876014220,5305678314021330),(-2039772595028460,-1869791545442755),(-5381801554707744,-5112711476972357),(-5439393586742557,-4759469388399738),(-6727251943384680,-6458161865649292),(-679924198342820,0),(-1076360310941549,-19752427677676)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L23568S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23568S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23568S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L23568S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23568S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23568S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L23568S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23568S5O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23568S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L23568S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23568S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23568S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L23568S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23568S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23568S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L23578S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23578S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23578S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L23680S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23680S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23680S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L23680S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23680S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23680S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L23831S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L23831S3O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L23831S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L24098S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24098S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24098S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L24098S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24098S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24098S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L24098S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24098S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24098S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP768L24228S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24228S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24228S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP768L24377S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24377S6O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24377S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP768L24377S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24377S7O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24377S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP768L24377S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L24377S8O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L24377S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0053
