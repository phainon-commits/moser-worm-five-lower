import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0014
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7553,2,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-10811960240198398),(-21757574346970227,-19037877553598949),(-15512318172121040,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7553,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-12005540242241146),(-19037877553598949,-17024363916773813),(-15413269244508385,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7561,0,0),[(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21757574346970227,-20397725950284588),(-12756136817448508,-11839963420357035),(-20397725950284588,-19037877553598949),(-15069044353181680,-13992684042240132),(-5099431487571148,-4759469388399738),(-3229080932824647,-2273747115677320)]),((0,7561,1,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-17678029156913310),(-15069044353181680,-12954949484006673),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]),((0,7561,2,0),[(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12886200774686968,-11839963420357035),(-20397725950284588,-19716397439505961),(-15118600522329384,-15069044353181680),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]),((0,7561,3,0),[(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-12565166899425430,-11839963420357035),(-20397725950284588,-19037877553598949),(-14797567367643787,-13633262924906767),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098)]),((0,7567,2,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-14941334517540439,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]),((0,7572,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(-12916323731298583,-10880012873159698),(-21757574346970227,-19037877553598949),(-15934955416703877,-15069044353181680),(-4419507289228328,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7572,3,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10769472921025815),(-21757574346970227,-19037877553598949),(-15512290790235305,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7572,5,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11340819745880366),(-19037877553598949,-16318180760227671),(-15413209436705333,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7601,0,0),[(63668139768255964,66026219018932111),(33602629322135091,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12109053498092422,-11839963420357035),(-20397725950284588,-19037877553598949),(-15032044940371025,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2421810699618486)]),((0,7601,3,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12577487306854034,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]),((0,7601,4,0),[(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12382559265190453,-11839963420357035),(-20397725950284588,-19037877553598949),(-14635350591369663,-13992684042240132),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]),((0,7601,6,0),[(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,7958517471031995),(-21077650148627408,-20397725950284588),(-12291203926893228,-11839963420357035),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2690900777353873,-2152720621883098)]),((0,7607,3,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-15354000432260308,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]),((0,7607,5,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-11096541619788029),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7553S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7553S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7553S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7553S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7553S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7553S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L7561S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7561S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7561S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L7561S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7561S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7561S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L7561S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7561S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7561S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L7561S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7561S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7561S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L7567S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7567S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7567S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L7572S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7572S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7572S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7572S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7572S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7572S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7572S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7572S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7572S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7601S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7601S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7601S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L7601S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7601S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7601S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L7601S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7601S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7601S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L7601S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7601S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7601S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L7607S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7607S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7607S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L7607S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7607S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7607S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0014
