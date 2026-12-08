import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0015
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7628,0,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-8683002051101188),(-19037877553598949,-16318180760227671),(-15251111555461372,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7628,1,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(-10763603109415486,-8655621606518657),(-21757574346970227,-19037877553598949),(-15410139062623377,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7628,3,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16318180760227671,-10891200535210027),(-15410706155888456,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7635,0,0),[(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-13248961761503989,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,7635,1,0),[(64847179393594037,66026219018932111),(28296951008113761,31834069884127981),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-13664081237300850,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,7635,2,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-13548718470398008,-12916323731298583),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,7642,0,0),[(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-13797968570478962,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7642,1,0),[(64847179393594037,66026219018932111),(28296951008113761,31834069884127981),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-14088077488107242,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7645,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-13615561256355411,-12916323731298583),(-4419507289228328,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,7645,3,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10828722277723501),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]),((0,7657,0,0),[(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14896116936129759,-12916323731298583),(-4079545190056918,-2719696793371279),(-3498171010560034,-3229080932824647)]),((0,7657,2,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-21757574346970227,-19037877553598949),(-14175049562959141,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,7657,3,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14268380720484886,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7628S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7628S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7628S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7628S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7628S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7628S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L7628S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7628S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7628S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L7635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7635S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7635S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L7635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7635S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L7635S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7635S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7635S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L7635S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7635S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7635S3O0.localLedger at h
  simp at h
theorem linksP0L7642S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7642S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7642S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L7642S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7642S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7642S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7645S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7645S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7645S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7645S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7645S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7645S1O0.localLedger at h
  simp at h
theorem linksP0L7645S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7645S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7645S2O0.localLedger at h
  simp at h
theorem linksP0L7645S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7645S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7645S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7657S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7657S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7657S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L7657S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7657S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7657S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L7657S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7657S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7657S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0015
