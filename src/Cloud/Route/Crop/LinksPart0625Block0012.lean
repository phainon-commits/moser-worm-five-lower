import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0012
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,1935,0,0),[(63668139768255964,64257659580925000),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5650891632443131),(4079545190056917,5439393586742556),(-10763603109415486,-9208593024317596),(0,2719696793371278),(-2152720621883098,0)]),((625,1935,1,0),[(63668139768255964,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-8717189056016543),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1945,0,0),[(61310060517579817,61899580330248853),(309497901651244261,310382181370247816),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(2039772595028458,2719696793371278),(-9687242798473938,-8695836949751224),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1948,0,0),[(61310060517579817,61604820423914335),(310382181370247816,311266461089251372),(5305678314021330,7074237752028440),(10878787173485113,11218749272656522),(-5381801554707744,-5112711476972357),(2379734694199868,2719696793371278),(-9687242798473938,-8777304544994565),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]),((625,1949,0,0),[(61310060517579817,61899580330248853),(310382181370247816,311266461089251372),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-5381801554707744,-5247256515840051),(2719696793371278,4079545190056917),(-9687242798473938,-8730967188572535),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((625,1951,0,0),[(62489100142917890,63078619955586927),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-10763603109415486,-8826844140895641),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((625,1951,1,0),[(62489100142917890,63078619955586927),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-5112711476972357),(2719696793371278,4079545190056917),(-10763603109415486,-8826844140895641),(0,1359848396685639),(-2152720621883098,0)]),((625,1953,0,0),[(61310060517579817,61899580330248853),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(11558711371827932,12153431248244590),(-5381801554707744,-5216593667705104),(2163372175433783,2719696793371278),(-9948001937474629,-9610341492964779),(1359848396685639,2719696793371278),(-2152720621883098,-598546404876048)]),((625,1964,0,0),[(61310060517579817,61899580330248853),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(-5381801554707744,-5112711476972357),(4079545190056917,5439393586742556),(-9687242798473938,-8838192491380674),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1964,5,0),[(61310060517579817,63668139768255964),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10278812587095234,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]),((625,1970,6,0),[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4586826148484302),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,1976,0,0),[(63668139768255964,64847179393594037),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-6189071787913905),(8159090380113834,9518938776799473),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-36136883410020)]),((625,1981,5,0),[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6409136760969647,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,1986,0,0),[(66026219018932111,66615738831601147),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(4419507289228326,4759469388399736),(-10763603109415486,-9878020322720933),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,1986,1,0),[(66026219018932111,66615738831601147),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6727251943384680,-6458161865649292),(4079545190056917,4419507289228326),(-10763603109415486,-9884359949844390),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L1935S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1935S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1935S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L1935S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1935S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1935S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L1945S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1945S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1945S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L1948S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1948S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1948S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L1949S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1949S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1949S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L1951S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1951S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1951S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L1951S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1951S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1951S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L1953S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1953S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1953S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L1964S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1964S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1964S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L1964S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1964S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1964S4O0.localLedger at h
  simp at h
theorem linksP625L1964S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1964S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1964S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L1970S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1970S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1970S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L1976S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1976S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1976S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L1981S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1981S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1981S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L1986S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1986S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1986S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L1986S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L1986S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L1986S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0012
