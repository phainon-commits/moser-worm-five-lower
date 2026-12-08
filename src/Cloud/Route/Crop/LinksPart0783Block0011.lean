import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0011
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1630,5,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16432982198472957),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,1630,6,0),[(4716158501352293,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16400649956028139),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,1630,11,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16432889964752588),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,1630,12,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16432889964752588),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,1630,13,0),[(4716158501352293,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,16432882038417244),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]),((783,1635,1,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(10763603109415485,12914042387871342),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-4079545190056918,-3399620991714099),(3229080932824645,3767261088295419)]),((783,1635,5,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,12046883286820408),(-17678029156913310,-16318180760227671),(13674212535022581,15069044353181679),(-4079545190056918,-3399620991714099),(3229080932824645,3767261088295419)]),((783,1653,1,0),[(0,1179039625338073),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(11149916841419743,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,1695,0,0),[(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]),((783,1695,1,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(697152898861310,2152720621883097)]),((783,1695,6,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]),((783,1695,7,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(421366869199948,2152720621883097)]),((783,1695,8,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(421368310351829,2152720621883097)]),((783,1695,11,0),[(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1630S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1630S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1630S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1630S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1630S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1635S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1635S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1635S0O0.localLedger at h
  simp at h
theorem linksP783L1635S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1635S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1635S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1635S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1635S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1635S4O0.localLedger at h
  simp at h
theorem linksP783L1635S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1635S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1635S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1653S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1653S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1653S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1695S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1695S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1695S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1695S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1695S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1695S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1695S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1695S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0011
