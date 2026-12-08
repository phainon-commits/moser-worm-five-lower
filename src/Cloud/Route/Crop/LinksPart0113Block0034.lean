import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0034
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0034
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3760,0,0),[(63078619955586927,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16998104958570488,17678029156913308),(-8247460012002099,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9841582959143774),(4079545190056917,4249526239642621),(-2152720621883098,-1614540466412324)]),((113,3760,1,0),[(63078619955586927,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-8338519914163769,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9851239397320797),(4079545190056917,4249526239642621),(-2152720621883098,-1614540466412324)]),((113,3760,5,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7492859916869991,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((113,3760,9,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7503869596663046,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((113,3760,13,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5465556978561787),(6799241983428195,8159090380113834),(-10304572456387852,-9687242798473938),(4079545190056917,4419507289228326),(-2152720621883098,-1076360310941549)]),((113,3761,0,0),[(63078619955586927,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8402749891761357,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-9800164254090773),(4419507289228326,4589488338814031),(-2152720621883098,-1614540466412324)]),((113,3761,11,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5573963305336208),(6799241983428195,8159090380113834),(-10189299761477558,-9687242798473938),(4419507289228326,4759469388399736),(-2152720621883098,-1076360310941549)]),((113,3785,0,0),[(63668139768255964,64257659580925000),(86659412462348393,88427971900355503),(4421398595017775,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-8887542575809430),(2634706268578425,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,3790,0,0),[(63668139768255964,64257659580925000),(84890853024341283,85775132743344838),(5084608384270441,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-10541065480020332,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]),((113,3815,0,0),[(63668139768255964,64257659580925000),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5950552865025048),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3825,8,0),[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8790888122046655),(0,2719696793371278),(-1076360310941549,0)]),((113,3832,0,0),[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7506301540461826,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((113,3841,2,0),[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-10666781482034543,-10225422953944712),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((113,3841,6,0),[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-7205680140439352,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9177602494273764),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]),((113,3855,0,0),[(62783860049252408,63078619955586927),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-6458161865649292,-6189071787913905),(5439393586742556,6799241983428195),(-9608113472157127,-8694225741948536),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3760S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3760S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3760S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3760S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3760S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3760S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3760S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3760S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3760S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3760S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3760S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3760S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3760S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3760S13O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3760S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3761S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3761S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3761S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3761S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3761S11O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3761S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3785S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3785S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3790S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3790S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3790S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3815S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3815S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3815S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3817S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3817S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3817S2O0.localLedger at h
  simp at h
theorem linksP113L3825S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3825S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3825S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3832S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3832S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3832S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3841S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3841S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3841S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3841S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3841S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3841S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3855S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3855S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3855S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0034
