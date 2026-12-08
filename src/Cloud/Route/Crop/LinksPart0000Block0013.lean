import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0013
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,7473,1,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13652974279755843,-12916323731298583),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7473,2,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13652974279755843,-12916323731298583),(-19037877553598949,-16318180760227671),(-15815768553285443,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7473,3,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13303405597255286,-12916323731298583),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7473,4,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13652974279755843,-12916323731298583),(-16318180760227671,-13598483966856393),(-15615100403680800,-15069044353181680),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7473,5,0),[(61310060517579817,66026219018932111),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13303405597255286,-12916323731298583),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]),((0,7475,0,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(-13185413809033971,-12916323731298583),(-18570344464762810,-16318180760227671),(-16578004591657750,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,1,0),[(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(-13185413809033971,-12916323731298583),(-19037877553598949,-16318180760227671),(-16662471944540890,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,4,0),[(61310060517579817,66026219018932111),(31834069884127981,35371188760142201),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-16463520927402171,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,7,0),[(61310060517579817,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-16095568911510657,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,8,0),[(61310060517579817,66026219018932111),(38908307636156421,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13992684042240132,-12916323731298583),(-16318180760227671,-13598483966856393),(-15764654498954639,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,9,0),[(61310060517579817,66026219018932111),(35371188760142201,38908307636156421),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13776589802903849,-12916323731298583),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7475,10,0),[(61310060517579817,66026219018932111),(38908307636156421,42445426512170641),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(-13462059125504234,-12916323731298583),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7551,2,0),[(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-9606569277916893),(-16318180760227671,-10878787173485114),(-16793819968105106,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7551,5,0),[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-9039267766391631),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7552,0,0),[(61310060517579817,66026219018932111),(24759832132099540,28296951008113761),(7074237752028440,14148475504056880),(-19717801751941769,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17024732851655288,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,7552,2,0),[(61310060517579817,66026219018932111),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17023909953931375,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L7473S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L7473S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L7473S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L7473S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L7473S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7473S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7473S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L7475S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L7475S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L7475S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7475S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7475S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7475S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L7475S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7475S10O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7475S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L7551S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7551S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7551S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L7551S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7551S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7551S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP0L7552S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7552S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7552S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP0L7552S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7552S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7552S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0013
