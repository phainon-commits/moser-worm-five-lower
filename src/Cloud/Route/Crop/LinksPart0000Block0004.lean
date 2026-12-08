import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0004
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,4620,6,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11615449251157420,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11222956580464408),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((0,4627,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-22097536446141637,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14518115047597775,-12916323731298583),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((0,4627,1,0),[(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-22097536446141637,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14826168467869321,-12916323731298583),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]),((0,4627,2,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-14895864013974686,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,4627,3,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14185116008846239,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,4627,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-19037877553598949,-16399540989655894),(-14249490101631903,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,4627,5,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11626667897973185,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11191074697982327),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,4635,1,0),[(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12800234623847839,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4635,3,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9603009632771421,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8946854622613929),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4635,4,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4680,0,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(0,3537118876014220),(-24477271140341506,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-6793925033708122),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4700,0,0),[(58362461454234633,58951981266903670),(14148475504056880,17685594380071100),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-7534522176590841,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-6585617337983578),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4700,1,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-7589185788003953,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6952105143564241),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4704,1,0),[(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-6793925033708122),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,0,0),[(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,5305678314021330),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-8414201284605865,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,4707,1,0),[(56593902016227524,61310060517579817),(0,7074237752028440),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-2933924380734009,0),(-21757574346970227,-19037877553598949),(-4305441243766195,-1341007677716527),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L4620S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L4627S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L4627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L4627S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L4627S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L4627S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L4627S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4627S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4627S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L4635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4635S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L4635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4635S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4635S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L4635S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4635S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4635S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L4680S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4680S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4680S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L4700S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4700S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4700S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L4700S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4700S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4700S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L4704S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4704S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4704S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L4707S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L4707S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4707S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4707S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0004
