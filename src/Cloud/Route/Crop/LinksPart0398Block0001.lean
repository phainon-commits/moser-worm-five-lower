import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0398Block0001
import Cloud.Route.Crop.Target0398
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0398Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((398,937,0,0),[(0,589519812669036),(123799160660497704,127336279536511924),(223722768907899423,224607048626902978),(-19037877553598949,-17678029156913310),(8610882487532388,9655585015109314),(-19037877553598949,-16318180760227671),(9675689804421835,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]),((398,967,0,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12541181808673965),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,1,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12721049813183619),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,2,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12377719877174866),(-21757574346970227,-16318180760227671),(12916323731298582,17176898314137061),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,3,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12748319289071333),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,4,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12748319289071333),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,5,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12748319289071333),(-16318180760227671,-10878787173485114),(12916323731298582,16701339090189008),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,6,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12713134286478553),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,7,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,11222419030812886),(-21757574346970227,-16318180760227671),(9679356815382426,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,967,8,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,12748319289071333),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((398,1137,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11270119716914114),(-19037877553598949,-16318180760227671),(8818827733558921,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]),((398,1137,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11465205564708638),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]),((398,1137,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11464794836422622),(-21757574346970227,-16318180760227671),(12916323731298582,15995844804241867),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0398.rows batchQueries = true := by native_decide
theorem linksP398L937S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L937S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L937S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP398L967S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP398L967S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP398L967S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP398L967S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S3O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP398L967S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S4O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP398L967S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S5O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP398L967S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S6O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP398L967S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S7O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP398L967S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L967S8O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L967S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP398L1105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1105S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1105S0O0.localLedger at h
  simp at h
theorem linksP398L1105S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1105S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1105S1O0.localLedger at h
  simp at h
theorem linksP398L1105S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1105S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1105S2O0.localLedger at h
  simp at h
theorem linksP398L1137S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1137S0O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1137S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP398L1137S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1137S1O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1137S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP398L1137S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P398L1137S2O0.localLedger k = some b → Target0398.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P398L1137S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0398Block0001
