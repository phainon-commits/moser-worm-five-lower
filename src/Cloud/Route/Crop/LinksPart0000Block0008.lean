import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0008
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,6032,0,0),[(62489100142917890,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14389002971176556,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]),((0,6032,1,0),[(62489100142917890,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14697880009747956,-12916323731298583),(-4079545190056918,-2719696793371279),(-2421810699618486,-2152720621883098)]),((0,6032,2,0),[(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-14879799493959870,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6032,3,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-13208288131973340,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6032,4,0),[(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-9144335664834274),(-19037877553598949,-16318180760227671),(-14232240234195163,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6084,2,0),[(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10885779642410553),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6084,3,0),[(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11146912039748362),(-19037877553598949,-16318180760227671),(-17169323619851794,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6084,7,0),[(58951981266903670,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11049349660300709),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6084,8,0),[(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-11421888142052737),(-16318180760227671,-13598483966856393),(-16498063896832073,-15069044353181680),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]),((0,6084,9,0),[(58951981266903670,61310060517579817),(38908307636156421,42445426512170641),(3537118876014220,7074237752028440),(-17821064381798522,-16318180760227671),(-12916323731298583,-12170358297660039),(-16318180760227671,-14792084505313440),(-15946416177035610,-15069044353181680),(-4323296394992853,-2719696793371279),(-3229080932824647,-2312067344186690)]),((0,6094,3,0),[(56593902016227524,61310060517579817),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-9955761819776573),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((0,6101,0,0),[(64847179393594037,66026219018932111),(31834069884127981,35371188760142201),(6632097892526662,7074237752028440),(-19037877553598949,-17678029156913310),(-12671717743153373,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-3498171010560034,-3229080932824647)]),((0,6123,0,0),[(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(6189958033024885,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16165483512701897,-15069044353181680),(-4079545190056918,-2719696793371279),(-3767261088295421,-3229080932824647)]),((0,6123,2,0),[(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-16288343151688445,-15069044353181680),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L6023S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6023S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6023S4O0.localLedger at h
  simp at h
theorem linksP0L6032S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6032S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6032S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L6032S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6032S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6032S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L6032S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6032S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6032S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L6032S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6032S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6032S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L6032S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6032S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6032S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L6084S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6084S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6084S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L6084S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6084S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6084S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L6084S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6084S7O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6084S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L6084S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6084S8O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6084S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L6084S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6084S9O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6084S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L6094S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6094S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6094S1O0.localLedger at h
  simp at h
theorem linksP0L6094S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6094S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6094S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP0L6101S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6101S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6101S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP0L6123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6123S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP0L6123S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6123S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6123S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0008
