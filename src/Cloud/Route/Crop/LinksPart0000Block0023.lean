import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0023
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0023
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,9366,0,0),[(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-13054300332938348,-10878787173485114),(-13992684042240132,-12916323731298583),(-10878787173485114,-8658729450549512),(-16478131325169301,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9366,1,0),[(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-12725477752337250,-10878787173485114),(-14742369809458853,-13992684042240132),(-10878787173485114,-8972110088748282),(-16286136027583063,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]),((0,9371,1,0),[(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16060091355086084,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9371,3,0),[(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12464159446406824,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9371,4,0),[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8805878263334365),(-10878787173485114,-5439393586742557),(-16437782675387764,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9371,5,0),[(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-15644307508272193,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9372,0,0),[(60131020892241743,61310060517579817),(28296951008113761,35371188760142201),(7074237752028440,8842797190035550),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16568789866532180,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,9391,0,0),[(63078619955586927,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17127022209271829,-15069044353181680),(-2719696793371279,-1359848396685640),(-4264228623432142,-2152720621883098)]),((0,9435,0,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024712675528958,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9435,2,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17029530446266333,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9479,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,10611356628042660),(-20737688049455998,-20397725950284588),(-12916323731298583,-11225809340612370),(-19037877553598949,-16318180760227671),(-16221198444412023,-15069044353181680),(-2719696793371279,-2039772595028460),(-4305441243766195,-2152720621883098)]),((0,9479,2,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11328091492469507),(-19037877553598949,-16318180760227671),(-15923761990046026,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9479,4,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12226618705357033,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10806823974895374),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]),((0,9544,4,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16895040711602064,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,9544,6,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16525748424461445,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((0,9571,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-12916323731298583,-11244699959465353),(-16318180760227671,-13598483966856393),(-16536284685861671,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L9366S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9366S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9366S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L9366S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9366S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9366S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L9371S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9371S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9371S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L9371S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9371S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9371S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L9371S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9371S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9371S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L9371S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9371S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9371S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L9372S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9372S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9372S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L9391S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9391S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9391S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L9435S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9435S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9435S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L9435S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9435S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9435S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L9479S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9479S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9479S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L9479S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9479S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9479S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L9479S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9479S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9479S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L9544S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9544S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9544S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L9544S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9544S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9544S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L9571S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L9571S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L9571S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0023
