import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0029
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,3064,6,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-5729083849749476),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,3064,7,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5720451349983733),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,3064,8,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-5058808433464313),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,3064,9,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-5434668049725549),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,3168,2,0),[(66026219018932111,68384298269608258),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(18017991256084717,18357953355256127),(-7103935538233739,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8863473177672940),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,3168,3,0),[(66026219018932111,68384298269608258),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(18017991256084717,18357953355256127),(-7287577198943159,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8659636655658450),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,3170,0,0),[(66026219018932111,68384298269608258),(88427971900355503,90196531338362613),(3537118876014220,7074237752028440),(18017991256084717,18187972305670422),(-6996342021120067,-6458161865649292),(7819128280942424,8159090380113834),(-9687242798473938,-8726689849790444),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,3317,0,0),[(56593902016227524,58951981266903670),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(12918559768513571,13598483966856391),(-6592706904516986,-6458161865649292),(2039772595028458,2719696793371278),(-9407406411451704,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,3347,0,0),[(58657221360569151,58951981266903670),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6727251943384680,-6458161865649292),(1699810495857048,2039772595028458),(-9466322862064935,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,3379,3,0),[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6695721341673532),(4079545190056917,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((113,3381,0,0),[(58657221360569151,58951981266903670),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10574220620189063,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,3392,0,0),[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(2652839157010665,3537118876014220),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8703933341017326),(1359848396685639,2719696793371278),(-2152720621883098,-1883630544147711)]),((113,3404,4,0),[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-12091148987413847,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]),((113,3404,6,0),[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12200325609868533,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]),((113,3406,2,0),[(70742377520284405,75458536021636699),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8507428679196195,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]),((113,3431,1,0),[(61310060517579817,66026219018932111),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8599181054836570,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L3064S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3064S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3064S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L3064S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3064S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3064S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L3064S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3064S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3064S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L3064S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3064S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3064S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L3168S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3168S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3168S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L3168S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3168S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3168S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L3170S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3170S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3170S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L3317S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3317S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3317S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L3347S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3347S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3347S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L3379S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3379S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3379S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L3381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3381S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3381S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L3392S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3392S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3392S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L3404S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3404S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3404S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L3404S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3404S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3404S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L3406S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3406S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3406S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L3431S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L3431S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L3431S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0029
