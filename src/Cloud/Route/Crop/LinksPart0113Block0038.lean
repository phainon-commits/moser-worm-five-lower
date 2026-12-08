import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0038
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,4567,4,0),[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12390352293985655,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((113,4567,5,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8520026508361846,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((113,4571,1,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-12177156211081578,-10763603109415486),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]),((113,4571,2,0),[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-12655785809111587,-10763603109415486),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]),((113,4571,3,0),[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-12546584687074929,-10763603109415486),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]),((113,4571,4,0),[(63668139768255964,66026219018932111),(88427971900355503,91965090776369723),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8235577714745245,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]),((113,4571,5,0),[(63668139768255964,66026219018932111),(91965090776369723,95502209652383943),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8571923108163902,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-3229080932824647,-2152720621883098)]),((113,4907,0,0),[(73100456770960552,75458536021636699),(91965090776369723,92849370495373278),(7074237752028440,10611356628042660),(16318180760227669,16658142859399078),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11640114565596602),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((113,5187,1,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-11155997061204665,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5187,2,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-11988221199514131,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5187,3,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-5031933112615987),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5187,4,0),[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4994079817315983),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5187,5,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4387243186245871),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5187,6,0),[(61310060517579817,66026219018932111),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4349390611521807),(0,1359848396685639),(-2152720621883098,-1076360310941549)]),((113,5222,0,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7516377611530217),(10878787173485113,12238635570170752),(-6458161865649292,-4306359257514237),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((113,5222,1,0),[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7516377611530217),(10878787173485113,12238635570170752),(-6458161865649292,-4598130543836972),(0,1359848396685639),(-10604360150047307,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L4567S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4567S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4567S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L4567S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4567S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4567S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L4571S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4571S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4571S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L4571S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4571S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4571S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L4571S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4571S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4571S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L4571S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4571S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4571S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L4571S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4571S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4571S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L4907S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L4907S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L4907S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5187S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5187S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5187S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5187S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5187S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5187S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5187S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5187S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5222S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5222S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5222S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5222S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5222S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5222S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0038
