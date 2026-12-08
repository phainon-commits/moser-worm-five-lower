import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0402Block0000
import Cloud.Route.Crop.Target0402
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0402Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((402,596,0,0),[(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,679924198342819),(0,4281453991286909)]),((402,596,1,0),[(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,679924198342819),(0,3862885118463453)]),((402,598,1,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-8610882487532389,-2318838596298434),(0,2719696793371278),(0,4305441243766194)]),((402,598,2,0),[(56593902016227524,66026219018932111),(155633230544625685,169781706048682566),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-3937843751237347),(0,2719696793371278),(0,4305441243766194)]),((402,598,3,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-13804159038382760,-8610882487532389),(0,2719696793371278),(0,4305441243766194)]),((402,598,4,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-3009013437753111),(0,2719696793371278),(0,4305441243766194)]),((402,598,5,0),[(56593902016227524,66026219018932111),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-3704089636754249),(0,2719696793371278),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0402.rows batchQueries = true := by native_decide
theorem linksP402L596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L596S0O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP402L596S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L596S1O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L596S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP402L598S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S1O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP402L598S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S2O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP402L598S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S3O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP402L598S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S4O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP402L598S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P402L598S5O0.localLedger k = some b → Target0402.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P402L598S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0402Block0000
