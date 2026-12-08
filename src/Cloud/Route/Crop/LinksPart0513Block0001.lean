import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0001
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,977,0,0),[(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-837810042999286),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((513,977,1,0),[(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1809064264973351),(-6119317785085377,-5439393586742557),(-2152720621883098,0)]),((513,977,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,-512877851900296),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]),((513,1051,1,0),[(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7390705306954301,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-5084259175678509),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((513,1051,2,0),[(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7232760825430686,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4422271823859588),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]),((513,1064,0,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-7802125345873255,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8839014578456656,-8159090380113836),(-2152720621883098,0)]),((513,1064,2,0),[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7705230940322334,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3841374485491249),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((513,2172,0,0),[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-24477271140341506,-21757574346970227),(-4305441243766195,-1841439741974592),(-19037877553598949,-16318180760227671),(-7197430987073890,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2172,2,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2791966597023647),(-16318180760227671,-12274072954486650),(-6066652060538958,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2665,0,0),[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-5381801554707744,-4305441243766195),(-16318180760227671,-13598483966856393),(-6187057417872574,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2665,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2465249539320338),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2738,0,0),[(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-59758803887534),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2788,3,0),[(58362461454234633,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-6458161865649292,-4556335698143093),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2788,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2313786638380435),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((513,2802,1,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-4305441243766195,-2503639663695925),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((513,2830,0,0),[(58362461454234633,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-1614540466412324,-1076360310941549),(-16318180760227671,-13598483966856393),(-2152720621883098,-898306716649768),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L977S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L977S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L977S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L977S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L977S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L977S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L977S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L977S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L977S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L1051S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L1051S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L1051S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L1051S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L1051S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L1051S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L1064S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L1064S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L1064S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L1064S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L1064S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L1064S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L2172S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2172S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2172S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L2172S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2172S2O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2172S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L2665S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2665S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2665S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L2665S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2665S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2665S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L2738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2738S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2738S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L2788S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2788S3O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2788S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L2788S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2788S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2788S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L2802S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2802S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2802S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L2830S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L2830S0O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L2830S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0001
