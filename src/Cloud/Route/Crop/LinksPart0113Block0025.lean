import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0025
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,2783,3,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-12569733909735553,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,4,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-10645541785615924,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,5,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-11207153629515951,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,6,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-11768766914567860,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2783,7,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-12261934852770962,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,13598483966856391),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-8610882487532389,-5496270086868573),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,1,0),[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(13598483966856391,16318180760227669),(-8067181279206429,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4327954197871464),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,2,0),[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,13598483966856391),(-8476567852821632,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,4,0),[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8492127969678182,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,5,0),[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-7014769309643385,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6557916957683517),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,6,0),[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,19037877553598947),(-7408155494502466,-6458161865649292),(0,5439393586742556),(-8610882487532389,-5869307207171344),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,7,0),[(56593902016227524,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-7671502942281001,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6588181147179447),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2785,8,0),[(56593902016227524,58951981266903670),(91965090776369723,99039328528398163),(0,7074237752028440),(16318180760227669,19037877553598947),(-8276864554401157,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-5901478761181457),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,2786,5,0),[(58951981266903670,61310060517579817),(99039328528398163,106113566280426603),(0,7074237752028440),(19037877553598947,21757574346970226),(-7145839190894615,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6007450261853336),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L2783S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L2783S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L2783S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L2783S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L2783S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2783S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2783S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L2785S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L2785S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L2785S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L2785S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L2785S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L2785S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L2785S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L2785S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S8O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L2785S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2785S9O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2785S9O0.localLedger at h
  simp at h
theorem linksP113L2786S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2786S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2786S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L2811S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L2811S4O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L2811S4O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0025
