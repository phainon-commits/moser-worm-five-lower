import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0021
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,8626,0,0),[(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-10763603109415486,-9953344287496600),(-13598483966856393,-12238635570170754),(-13879795733116552,-12916323731298583),(-2719696793371279,-836672253589427),(-2421810699618486,-2152720621883098)]),((0,8627,0,0),[(60131020892241743,61310060517579817),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-14646420078965769,-12916323731298583),(-2719696793371279,0),(-2421810699618486,-2152720621883098)]),((0,8627,1,0),[(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9854957569173154),(-13598483966856393,-11774418391668253),(-13989081883114176,-12916323731298583),(-2719696793371279,-405071764884211),(-3229080932824647,-2152720621883098)]),((0,8627,2,0),[(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-10964790794273141),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]),((0,8627,3,0),[(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11035852552361465),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]),((0,8651,0,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024589457043153,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,8651,2,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17029530446266333,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,8897,0,0),[(65436699206263074,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-9951473672355376),(-17678029156913310,-16318180760227671),(-14102117189729592,-12916323731298583),(-1359848396685640,-1019886297514230),(-3135574675345389,-2152720621883098)]),((0,8897,1,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8641079663465862),(-19037877553598949,-16318180760227671),(-13922792499478984,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]),((0,8897,5,0),[(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8836447256453075),(-16318180760227671,-13598483966856393),(-14441984758344824,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)]),((0,8897,6,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-14183091911029714,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L8626S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8626S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8626S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L8627S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8627S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8627S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L8627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8627S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L8627S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8627S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8627S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L8627S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8627S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8627S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L8651S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8651S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8651S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L8651S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8651S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8651S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L8897S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L8897S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L8897S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S2O0.localLedger at h
  simp at h
theorem linksP0L8897S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S3O0.localLedger at h
  simp at h
theorem linksP0L8897S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S4O0.localLedger at h
  simp at h
theorem linksP0L8897S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L8897S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L8897S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S7O0.localLedger at h
  simp at h
theorem linksP0L8897S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L8897S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L8897S8O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0021
