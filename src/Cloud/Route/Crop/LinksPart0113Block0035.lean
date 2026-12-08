import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0035
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0035
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3860,0,0),[(63078619955586927,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-9542716161536125,-8610882487532389),(0,2719696793371278),(-2152720621883098,-606740073894101)]),((113,3860,1,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9315432098421693,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3860,2,0),[(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9474666410878587,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-313831718737447)]),((113,3860,3,0),[(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9713132371435825,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3866,0,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,18017991256084717),(-8300330830475548,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-9564374512576104),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]),((113,3866,1,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-12315478689172725,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3907,1,0),[(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10146026293954021,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3914,0,0),[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17848010206499012,18017991256084717),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-9384634770583838,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-405236056198618)]),((113,3914,1,0),[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-5919981710178518,-5650891632443131),(5439393586742556,6799241983428195),(-9443164271917085,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-343825692255734)]),((113,3914,2,0),[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9513583276266591,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((113,3914,3,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9371234219820604,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1018784131577422)]),((113,3914,4,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-9926512201204698,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((113,3914,5,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9911272740641617,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]),((113,3914,6,0),[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-9531023375751590,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3914,7,0),[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9513583276266591,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3914,8,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9634558609169047,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-515964799228881)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3860S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3860S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3860S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3860S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3860S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3860S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3860S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3860S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3860S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3860S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3860S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3860S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3866S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3866S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3866S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3866S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3866S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3866S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3907S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3907S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3907S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3914S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3914S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3914S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3914S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3914S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3914S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3914S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3914S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L3914S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0035
