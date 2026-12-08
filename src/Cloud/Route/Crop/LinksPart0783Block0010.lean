import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0010
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,1601,1,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,14445326068980362),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]),((783,1601,3,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12156941894226118),(-16318180760227671,-13598483966856393),(12916323731298582,14611828830947862),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]),((783,1601,10,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12239826862344185),(-16224710531545432,-13598483966856393),(12916323731298582,14944033795013100),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]),((783,1626,2,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,12837085598014776),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,6,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(15069044353181679,16063156685136457),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,7,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16063156685136457),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,8,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16021041183149109),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,9,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16063133626706365),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,15,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(10763603109415485,12345173623675755),(-18402371007300996,-16318180760227671),(13408376217945977,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,17,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(15069044353181679,16063113450580034),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,18,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(15069044353181679,16063105524244690),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,19,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,12741212248571372),(-19037877553598949,-16318180760227671),(15069044353181679,16045381517839181),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,20,0),[(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(10763603109415485,11990539292314331),(-18124093226037803,-16318180760227671),(15069044353181679,15999261775351145),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,21,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16063105524244690),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1626,22,0),[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(10763603109415485,12875910950258352),(-19037877553598949,-16318180760227671),(15069044353181679,16053569422249711),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]),((783,1630,4,0),[(0,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16432982198472957),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L1601S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1601S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1601S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L1601S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1601S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1601S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L1601S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1601S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1601S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L1626S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L1626S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L1626S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L1626S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L1626S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L1626S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L1626S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L1626S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L1626S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L1626S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S20O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L1626S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L1626S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1626S22O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1626S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L1630S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L1630S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L1630S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0010
