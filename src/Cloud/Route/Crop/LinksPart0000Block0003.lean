import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0003
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,2737,0,0),[(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-5883870767502349),(-13598483966856393,-10878787173485114),(-12208581968993399,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((0,2737,1,0),[(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((0,2737,2,0),[(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6416519061478833,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5558981090383842),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]),((0,2770,0,0),[(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]),((0,2770,1,0),[(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4862359255990591),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]),((0,2770,2,0),[(66026219018932111,70742377520284405),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6404249814941995,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5486797395556347),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]),((0,2770,3,0),[(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6232104943361325,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5636275109780506),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]),((0,2773,0,0),[(69563337894946331,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12887351534463753,-10399395926686122),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]),((0,4555,0,0),[(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-13102621434924241),(-5439393586742557,-2719696793371279),(-4305441243766195,-2192557662746965)]),((0,4620,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14295807281927602,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((0,4620,1,0),[(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-22437498545313047,-21757574346970227),(-11301783264886261,-10763603109415486),(-21757574346970227,-19037877553598949),(-14598133564625013,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((0,4620,2,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-14908038865063334,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((0,4620,3,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14210101979578891,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]),((0,4620,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-19037877553598949,-17115906604815537),(-14152484006810223,-13218394209537159),(-5439393586742557,-4079545190056918),(-2152720621883098,-1213623542400337)]),((0,4620,5,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11682423181935972,-10763603109415486),(-21757574346970227,-19037877553598949),(-12916323731298583,-11144536300872931),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L2737S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2737S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2737S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L2737S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2737S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2737S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L2737S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2737S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2737S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L2770S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2770S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2770S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L2770S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2770S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2770S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L2770S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2770S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2770S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L2770S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2770S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2770S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L2773S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L2773S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L2773S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L4555S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4555S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4555S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L4555S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4555S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4555S4O0.localLedger at h
  simp at h
theorem linksP0L4620S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L4620S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L4620S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L4620S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L4620S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L4620S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L4620S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L4620S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0003
