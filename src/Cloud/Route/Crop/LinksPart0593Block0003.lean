import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0593Block0003
import Cloud.Route.Crop.Target0593
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0593Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((593,1533,2,0),[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-90598012983886)]),((593,1538,1,0),[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-180762959827605)]),((593,1541,2,0),[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-177281136883692)]),((593,1548,1,0),[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4903561067685538),(0,1359848396685639),(-1076360310941549,-297264236716246)]),((593,1557,2,0),[(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-276894996033605)]),((593,1558,2,0),[(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-358934007997667)]),((593,1621,1,0),[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,-107067496677195)]),((593,1641,4,0),[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,-418944292888393)]),((593,1780,1,0),[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(5439393586742556,6119317785085375),(-5160101955131250,-4843621399236970),(-339962099171410,0),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-1614540466412324,-1076360310941549)]),((593,1801,4,0),[(61310060517579817,62489100142917890),(333373454064340247,334257733783343802),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-97637319345451)]),((593,1810,2,0),[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(5305678314021330,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,-339962099171410),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-1076360310941549,-88325316467930)]),((593,1923,0,0),[(61310060517579817,63668139768255964),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3901806127163115,-3767261088295421),(-1359848396685640,-290612600210605),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,-193105705110362)]),((593,1923,1,0),[(61310060517579817,63668139768255964),(333815593923842024,334257733783343802),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-4036351166030808,-3901806127163115),(-1359848396685640,-215576145235149),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,-130510714321495)]),((593,1926,5,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(7074237752028440,10611356628042660),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-173786343572853)]),((593,1928,8,0),[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(7074237752028440,10611356628042660),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-70592663151136)]),((593,1993,1,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,0),(-6187053094416932,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0593.rows batchQueries = true := by native_decide
theorem linksP593L1533S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1533S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1533S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP593L1538S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1538S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1538S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP593L1541S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1541S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1541S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP593L1548S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1548S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1548S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP593L1557S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1557S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1557S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP593L1558S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1558S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1558S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP593L1621S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1621S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1621S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP593L1641S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1641S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1641S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP593L1780S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1780S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1780S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP593L1801S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1801S4O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1801S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP593L1810S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1810S2O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1810S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP593L1923S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1923S0O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1923S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP593L1923S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1923S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1923S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP593L1926S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1926S5O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1926S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP593L1928S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1928S8O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1928S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP593L1993S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P593L1993S1O0.localLedger k = some b → Target0593.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P593L1993S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0593Block0003
