import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0012
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,6569,4,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11741452762971843),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,6569,5,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10264543742323843),(10878787173485113,16318180760227669),(9082457647106084,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,6569,6,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11741452762971843),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,6569,7,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11089624811336329),(16318180760227669,20111167130170571),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]),((382,6589,1,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10682388436327218),(16318180760227669,19037877553598947),(9391569593434047,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839)]),((382,6616,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11708038936040515),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,6996342021120065)]),((382,6616,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11267970959459903),(16318180760227669,21757574346970226),(9022235512888886,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,6616,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11484950786626912),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,6616,3,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11661251940231689),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388)]),((382,6632,0,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11355362409509102),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,6996342021120065)]),((382,6632,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11388762545497562),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]),((382,6632,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11293343158896598),(16318180760227669,21757574346970226),(8841199454779877,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]),((382,6632,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11388815147541210),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]),((382,6632,4,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11388865587857037),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L6569S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L6569S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L6569S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L6569S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L6569S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6569S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6569S8O0.localLedger at h
  simp at h
theorem linksP382L6589S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6589S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6589S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L6589S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6589S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6589S3O0.localLedger at h
  simp at h
theorem linksP382L6616S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6616S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6616S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L6616S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6616S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6616S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L6616S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6616S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6616S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L6616S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6616S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6616S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L6632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6632S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6632S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L6632S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6632S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6632S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L6632S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6632S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6632S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L6632S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6632S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6632S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L6632S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L6632S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L6632S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0012
