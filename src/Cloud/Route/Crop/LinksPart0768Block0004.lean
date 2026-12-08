import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0768Block0004
import Cloud.Route.Crop.Target0768
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0768Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((768,2089,1,0),[(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-10763603109415486,-8668099820078205),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]),((768,2147,4,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-10252275216362946,-8610882487532389),(-16318180760227671,-10878787173485114),(-8610882487532389,-6065161188918313),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,2246,0,0),[(63078619955586927,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,4421398595017775),(-19037877553598949,-17678029156913310),(-6458161865649292,-5381801554707744),(-19037877553598949,-16318180760227671),(-6458161865649292,-4983649480578993),(-5779355685913967,-5439393586742557),(-1076360310941549,0)]),((768,2356,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4883232179255557),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2356,1,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5589315175745988),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2356,2,0),[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4479014296860695),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((768,2392,0,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4523190646037527),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2392,1,0),[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8558226400689173,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-5948154067719525),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2417,0,0),[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4714994270423624),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((768,2768,0,0),[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11551104701985312,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8953356379323971),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,2768,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11676814939392000,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]),((768,2779,0,0),[(73100456770960552,75458536021636699),(374934600857507334,382008838609535774),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11521856524565317,-10763603109415486),(-19037877553598949,-16318180760227671),(-17190025046042951,-14673804847003942),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0768.rows batchQueries = true := by native_decide
theorem linksP768L2089S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2089S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2089S0O0.localLedger at h
  simp at h
theorem linksP768L2089S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2089S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2089S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP768L2147S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2147S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2147S1O0.localLedger at h
  simp at h
theorem linksP768L2147S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2147S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2147S2O0.localLedger at h
  simp at h
theorem linksP768L2147S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2147S4O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2147S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP768L2246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2246S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP768L2356S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2356S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2356S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP768L2356S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2356S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2356S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP768L2356S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2356S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2356S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP768L2392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2392S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP768L2392S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2392S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2392S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP768L2417S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2417S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2417S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP768L2768S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2768S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2768S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP768L2768S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2768S1O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2768S1O0.localLedger at h
  simp at h
theorem linksP768L2768S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2768S2O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2768S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP768L2779S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P768L2779S0O0.localLedger k = some b → Target0768.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P768L2779S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0768Block0004
