import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0036
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3914,9,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,6799241983428195),(-9926512201204698,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3914,10,0),[(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9911272740641617,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,3924,0,0),[(64847179393594037,66026219018932111),(88427971900355503,88870111759857280),(5305678314021330,7074237752028440),(17763019681706160,17848010206499012),(-6189071787913905,-5919981710178518),(6799241983428195,7479166181771014),(-9149062643003164,-8652843786268494),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]),((113,3924,1,0),[(64847179393594037,66026219018932111),(88870111759857280,89312251619359058),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6189071787913905,-5919981710178518),(6799241983428195,7479166181771014),(-9149062643003164,-8613339651489081),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]),((113,3924,2,0),[(64847179393594037,66026219018932111),(88427971900355503,88870111759857280),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6189071787913905,-5919981710178518),(6799241983428195,7479166181771014),(-9149062643003164,-8644322975773509),(3399620991714097,4079545190056917),(-1614540466412324,-1076360310941549)]),((113,3925,1,0),[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,7479166181771014),(-9162185051453410,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,3925,2,0),[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,7479166181771014),(-9509617226290743,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,3976,1,0),[(66026219018932111,68384298269608258),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7169014354289093,-6458161865649292),(6799241983428195,7139204082599604),(-9687242798473938,-8988815200774095),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3976,2,0),[(66026219018932111,68384298269608258),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7337544096376880,-6458161865649292),(6799241983428195,7139204082599604),(-9687242798473938,-8618239567883660),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3976,5,0),[(66026219018932111,68384298269608258),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7169014354289093,-6458161865649292),(6799241983428195,7139204082599604),(-9687242798473938,-8988815200774095),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3976,6,0),[(66026219018932111,68384298269608258),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7337544096376880,-6458161865649292),(6799241983428195,7139204082599604),(-9687242798473938,-8618239567883660),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3978,1,0),[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7392434689211212,-6458161865649292),(7139204082599604,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3978,3,0),[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7392433968635271,-6458161865649292),(7139204082599604,7479166181771014),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]),((113,3982,2,0),[(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-10763603109415486,-9008425674991517),(2719696793371278,4079545190056917),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3914S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3914S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3914S10O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3914S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3924S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3924S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3924S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3924S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3924S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3924S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3924S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3924S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3924S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3925S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3925S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3925S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3925S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3925S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3925S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3925S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3925S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3925S3O0.localLedger at h
  simp at h
theorem linksP113L3951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3951S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3951S0O0.localLedger at h
  simp at h
theorem linksP113L3976S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3976S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3976S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3976S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3976S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3976S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3976S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3976S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3976S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3976S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3978S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3978S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3978S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3978S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3978S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3982S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3982S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3982S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0036
