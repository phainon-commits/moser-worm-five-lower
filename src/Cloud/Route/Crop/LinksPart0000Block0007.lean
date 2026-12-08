import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0007
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,5989,5,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288392150852391,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,5990,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-11327925760003219),(-19037877553598949,-16318180760227671),(-15574493067136666,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,5990,6,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12226574029648729,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10806822533743494),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,5998,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16943858290410879,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,5998,5,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288355401479432,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,5998,6,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-10962098722559884),(-16318180760227671,-13598483966856393),(-16146167033468150,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,5999,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-12378143575827809,-11839963420357035),(-21015329967487802,-19037877553598949),(-15069044353181680,-13609544447253243),(-4079545190056918,-2719696793371279),(-3229080932824647,-2172504034326210)]),((0,5999,3,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-16235640227409105,-15069044353181680),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,5999,6,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-13598483966856393,-10878787173485114),(-14695374567203257,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6000,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(4863538454519552,5305678314021330),(-20397725950284588,-19037877553598949),(-11301783264886261,-10763603109415486),(-20397725950284588,-19037877553598949),(-14425807828483309,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6023,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-13936812024975003,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)]),((0,6023,1,0),[(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14332918384009016,-12916323731298583),(-5439393586742557,-4079545190056918),(-2421810699618486,-2152720621883098)]),((0,6023,2,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14196189099322048,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L5989S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5989S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5989S4O0.localLedger at h
  simp at h
theorem linksP0L5989S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5989S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5989S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L5990S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5990S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5990S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L5990S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5990S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5990S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L5998S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5998S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5998S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L5998S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5998S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5998S4O0.localLedger at h
  simp at h
theorem linksP0L5998S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5998S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5998S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L5998S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5998S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5998S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L5999S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5999S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5999S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L5999S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5999S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5999S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L5999S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L5999S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L5999S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L6000S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6000S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6000S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L6023S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6023S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6023S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L6023S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6023S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6023S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L6023S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6023S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6023S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L6023S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6023S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6023S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0007
