import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0025
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,3535,5,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-7791326794830731,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3535,8,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-5973329549924497,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3535,9,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,16318180760227669),(-5479932468572355,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4543959806367079),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3535,10,0),[(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6485274255982002),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]),((369,3542,1,0),[(61310060517579817,66026219018932111),(211784992701351430,212227132560853208),(7074237752028440,7516377611530217),(13598483966856391,14958332363542030),(-6129002776084037,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6576187881227774),(2549715743785573,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,3542,2,0),[(61310060517579817,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(14958332363542030,16318180760227669),(-6083759974515443,-4305441243766195),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2379734694199868,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,3542,3,0),[(61310060517579817,66026219018932111),(211342852841849652,212227132560853208),(7074237752028440,7958517471031995),(14958332363542030,16318180760227669),(-6114785092204413,-4305441243766195),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2379734694199868,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,3549,0,0),[(56593902016227524,61310060517579817),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(14958332363542030,16318180760227669),(-5376673215740064,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5183226678209901),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,3549,1,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-5129123674878405,-4305441243766195),(5439393586742556,6799241983428195),(-6458161865649292,-5277021886641251),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]),((369,3570,0,0),[(56593902016227524,61310060517579817),(211342852841849652,212227132560853208),(7074237752028440,7516377611530217),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4429883267517814),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]),((369,3570,1,0),[(61310060517579817,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-6382884738309749,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4717517006790892),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((369,3578,0,0),[(56593902016227524,61310060517579817),(211342852841849652,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-7092376058998174,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7578199166640989),(4079545190056917,4419507289228326),(-1614540466412324,-1076360310941549)]),((369,3578,1,0),[(56593902016227524,61310060517579817),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-7095865808277431,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-7117913270325215),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]),((369,3624,0,0),[(62489100142917890,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,7958517471031995),(17678029156913308,18017991256084717),(-7029146961381773,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-7883730571121207),(3399620991714097,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,3624,1,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7188266702264147,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]),((369,3624,5,0),[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-7196770218936563,-6458161865649292),(8159090380113834,8839014578456653),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L3535S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L3535S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L3535S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S9O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L3535S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3535S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3535S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L3542S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3542S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3542S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L3542S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3542S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3542S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L3542S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3542S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3542S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L3549S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3549S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3549S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L3549S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3549S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3549S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L3570S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3570S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3570S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L3570S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3570S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3570S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L3578S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3578S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3578S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L3578S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3578S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3578S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L3624S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3624S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3624S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L3624S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3624S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3624S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L3624S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L3624S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L3624S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0025
