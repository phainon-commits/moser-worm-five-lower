import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0129Block0000
import Cloud.Route.Crop.Target0129
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0129Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((129,1023,0,0),[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-7624357099653865,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-8839014578456656,-8159090380113836),(-4305441243766195,0)]),((129,1026,1,0),[(66026219018932111,70742377520284405),(0,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-7566859463067241,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4120924803865152),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1026,3,0),[(66026219018932111,70742377520284405),(0,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-16172532186550687,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1026,4,0),[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-14931847414709406,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1026,5,0),[(66026219018932111,70742377520284405),(0,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-7315638587789350,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-3603268812904201),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1026,6,0),[(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-7337446818624929,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-2738019238095272),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1026,8,0),[(66026219018932111,70742377520284405),(28296951008113761,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-13046249337956490,-8610882487532389),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((129,1305,0,0),[(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-21280609999938434,-16318180760227671),(-8610882487532389,-6078010499087156),(-5439393586742557,-2719696793371279),(-2116712000990464,0)]),((129,1305,3,0),[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8609424041829061,-5334207513845691),(-21757574346970227,-16318180760227671),(-8610882487532389,-5237393812800092),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((129,1305,4,0),[(56593902016227524,58951981266903670),(0,7074237752028440),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8477378500754558,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((129,1305,8,0),[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-7125877796194228,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4740393851746054),(-5439393586742557,-2719696793371279),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0129.rows batchQueries = true := by native_decide
theorem linksP129L1023S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1023S0O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1023S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP129L1026S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S1O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP129L1026S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S3O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP129L1026S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S4O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP129L1026S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S5O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP129L1026S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S6O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP129L1026S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S8O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP129L1026S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S9O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S9O0.localLedger at h
  simp at h
theorem linksP129L1026S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1026S10O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1026S10O0.localLedger at h
  simp at h
theorem linksP129L1305S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1305S0O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1305S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP129L1305S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1305S2O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1305S2O0.localLedger at h
  simp at h
theorem linksP129L1305S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1305S3O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1305S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP129L1305S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1305S4O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1305S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP129L1305S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P129L1305S8O0.localLedger k = some b → Target0129.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P129L1305S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0129Block0000
