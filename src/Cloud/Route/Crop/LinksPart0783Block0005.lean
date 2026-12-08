import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0005
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,689,2,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(9273597621051092,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16150284404391477),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,3,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-17678029156913310,-16318180760227671),(15069044353181679,16150284404391477),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,6,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(9257538865643799,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16150236125803472),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,7,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(12916323731298582,13584278172479785),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,8,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(12916323731298582,13698570163535223),(-17678029156913310,-16318180760227671),(15069044353181679,16150284404391477),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,9,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17759909101738532),(12916323731298582,13644818801262631),(-17615383905952601,-16318180760227671),(15069044353181679,15746074448331959),(-6707056721791639,-5439393586742557),(3229080932824645,4093315936709521)]),((783,689,11,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,12,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(9241433272800382,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16150236125803472),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,689,13,0),[(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13872188612913967),(10763603109415485,12128144797344800),(-17678029156913310,-16318180760227671),(15069044353181679,16150236125803472),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]),((783,865,0,0),[(4716158501352293,9432317002704587),(438602740625763297,439487020344766852),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(5203731387169334,6458161865649291),(-19037877553598949,-17678029156913310),(10763603109415485,11479132135908349),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((783,1494,0,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-19377839652770359,-19037877553598949),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14704306826560198),(-5439393586742557,-2719696793371279),(684443380424900,4305441243766194)]),((783,1494,1,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14399120577955422),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1494,2,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14735661968029862),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,1494,3,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14399120577955422),(-2719696793371279,0),(0,3890828332855421)]),((783,1494,4,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,14735661968029862),(-2719696793371279,0),(0,4305441243766194)]),((783,1494,5,0),[(0,4716158501352293),(435065621749749076,436834181187756186),(0,7074237752028440),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14399120577955422),(-5439393586742557,-2719696793371279),(4305441243766194,8091066209902181)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L689S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L689S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L689S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L689S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L689S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L689S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L689S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L689S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L689S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L689S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L689S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L865S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1494S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1494S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1494S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1494S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1494S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1494S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1494S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1494S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0005
