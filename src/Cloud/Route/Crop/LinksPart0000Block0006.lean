import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0006
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,5782,3,0),[(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-16317499095388072,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]),((0,5937,0,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(0,7074237752028440),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024737895686871,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,5937,2,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17029530446266333,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,5944,1,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12280308818674693,-11839963420357035),(-20397725950284588,-19037877553598949),(-13992684042240132,-13153447979454834),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5944,3,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12252986020167391,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12951371824462690),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5944,4,0),[(62489100142917890,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-12378143575827809,-11839963420357035),(-20397725950284588,-19037877553598949),(-14995593885850999,-13992684042240132),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5949,1,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14917230531758812,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5949,3,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-14747122007785654,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5949,4,0),[(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11320532650854929,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11634869493326581),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5977,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-17678029156913310,-16318180760227671),(-14134019968913945,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5977,1,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-17678029156913310),(-14215339846089508,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5977,2,0),[(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14609804733131337,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5983,0,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-17678029156913310,-16318180760227671),(-14649625200748576,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5983,1,0),[(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(3537118876014220,5305678314021330),(-20397725950284588,-19037877553598949),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14630011844227393,-12937855981548996),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,5989,0,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-15893585710814822,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]),((0,5989,2,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943895039783839,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L5782S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5782S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5782S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L5937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5937S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L5937S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5937S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5937S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L5944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5944S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5944S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L5944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5944S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5944S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L5944S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5944S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5944S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L5949S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5949S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5949S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L5949S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5949S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5949S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L5949S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5949S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5949S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L5977S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5977S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5977S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L5977S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5977S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5977S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L5977S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5977S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5977S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L5983S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5983S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5983S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L5983S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5983S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5983S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L5989S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5989S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5989S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L5989S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5989S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5989S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0006
