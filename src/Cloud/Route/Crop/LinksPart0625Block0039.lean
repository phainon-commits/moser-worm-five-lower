import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0039
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5602,3,0),[(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(0,3537118876014220),(10878787173485113,12238635570170752),(-5449530649071813,-4305441243766195),(2719696793371278,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,5679,6,0),[(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-8359659450526676,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5804,6,0),[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(10878787173485113,13598483966856391),(-8281934526717665,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5804,10,0),[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(13598483966856391,16318180760227669),(-8487336860250600,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5806,7,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6856489039731553),(0,2719696793371278),(-2152720621883098,0)]),((625,5816,6,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8531058526009053,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5817,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8449118953524764,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5817,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8449118953524764,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5817,7,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8532197756570793,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((625,5825,3,0),[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-8610882487532389,-6466661058866064),(0,2719696793371278),(-2152720621883098,0)]),((625,5831,0,0),[(61310060517579817,63668139768255964),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-3849934207087016,-2152720621883098)]),((625,5831,10,0),[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(13978152907826442,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-3850579122553655,-2152720621883098)]),((625,5831,11,0),[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(13978152907826442,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]),((625,5831,12,0),[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(13978111114421900,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5831,13,0),[(61310060517579817,63668139768255964),(332489174345336692,333373454064340247),(3537118876014220,7074237752028440),(13978111114421900,16318180760227669),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5602S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5602S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5602S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5679S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5679S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5679S2O0.localLedger at h
  simp at h
theorem linksP625L5679S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5679S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5679S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5804S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5804S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5804S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5804S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5804S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5804S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5806S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5806S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5806S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5816S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5816S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5816S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L5817S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5817S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5817S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L5817S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5817S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5817S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L5817S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5817S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5817S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L5825S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5825S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5825S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L5831S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5831S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5831S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L5831S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5831S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5831S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L5831S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5831S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5831S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L5831S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5831S12O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5831S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L5831S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5831S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5831S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0039
