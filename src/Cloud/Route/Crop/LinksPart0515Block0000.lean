import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0000
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,161,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(-6355516543518204,-4305441243766195),(-10878787173485114,-5439393586742557),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(0,4305441243766194)]),((515,161,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-5439393586742557,0),(-6745082234741394,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-8072702332061615),(-5439393586742557,0),(0,4305441243766194)]),((515,170,3,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-7589391872722901,-5439393586742557),(-2021371157167001,0),(-10878787173485114,-8150812043422787),(-4843621399236970,-4305441243766195),(-5439393586742557,0),(0,3766807125452981)]),((515,170,4,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-8540725052249241,-5439393586742557),(-2770359406875435,0),(-10878787173485114,-6813067133564297),(-5381801554707744,-4843621399236970),(-5439393586742557,0),(0,4146942639344428)]),((515,170,5,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-9420366690315366,-5439393586742557),(-3405688331204084,0),(-10878787173485114,-5860704971595096),(-5919981710178518,-5381801554707744),(-5439393586742557,0),(0,4305441243766194)]),((515,170,6,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,14148475504056880),(-10247486268663185,-5439393586742557),(-3976658294841818,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(0,4305441243766194)]),((515,412,1,0),[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-428428513415665),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((515,434,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-1719078020962847,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,-800831526890902),(-6119317785085377,-5439393586742557),(0,1076360310941548)]),((515,435,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-1622538138774593,-1076360310941549),(-13598483966856393,-10878787173485114),(-2152720621883098,-1002113607196748),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]),((515,495,0,0),[(63668139768255964,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-1011812559354253),(-7479166181771017,-6799241983428197),(0,2152720621883097)]),((515,495,3,0),[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-341093988865756),(-8159090380113836,-6799241983428197),(0,2152720621883097)]),((515,869,1,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-3770536826520385,0),(-16318180760227671,-13598483966856393),(-4305441243766195,-529380482086862),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((515,869,2,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-34622232783343),(-6799241983428197,-5439393586742557),(0,4305441243766194)]),((515,999,1,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-7794093806441787,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]),((515,999,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1660326582239962),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,999,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-1015947224100149),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L161S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L161S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L161S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L161S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L161S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L161S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L170S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L170S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L170S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L170S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L170S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L170S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L170S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L170S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L170S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L170S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L170S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L170S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L412S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L412S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L412S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L434S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L434S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L434S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L435S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L435S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L435S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L495S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L495S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L495S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L495S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L495S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L495S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L869S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L869S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L869S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L869S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L869S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L869S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L999S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L999S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L999S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L999S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L999S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L999S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L999S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L999S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L999S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0000
