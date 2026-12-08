import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0028
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,13571,2,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11206917280607507),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,3,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11190795835093401),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,5,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,15890472822752384),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,6,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,16453956002369576),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,8,0),[(0,4716158501352293),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(1934043117800554,4329110001679833),(16318180760227669,21757574346970226),(8610882487532388,9712406030887922),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,9,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11206917280607507),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13571,10,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11204561717858407),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,14559,0,0),[(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,16902770329714513),(0,2719696793371278),(6458161865649291,7534522176590839)]),((382,14559,2,0),[(0,4716158501352293),(148558992792597245,155633230544625685),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,16122345513455151),(0,2719696793371278),(6458161865649291,8610882487532388)]),((382,14560,5,0),[(0,4716158501352293),(148558992792597245,155633230544625685),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17115934707277213),(0,2719696793371278),(4305441243766194,8610882487532388)]),((382,14560,6,0),[(0,4716158501352293),(155633230544625685,162707468296654125),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,15888165538591289),(0,2719696793371278),(4305441243766194,8610882487532388)]),((382,14570,0,0),[(4716158501352293,7074237752028440),(162707468296654125,169781706048682566),(17685594380071100,19454153818078210),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,14818654301963046),(0,1359848396685639),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L13571S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L13571S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L13571S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S4O0.localLedger at h
  simp at h
theorem linksP382L13571S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L13571S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L13571S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S7O0.localLedger at h
  simp at h
theorem linksP382L13571S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L13571S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L13571S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L13571S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S11O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S11O0.localLedger at h
  simp at h
theorem linksP382L14559S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14559S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14559S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L14559S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14559S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14559S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L14560S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14560S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14560S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L14560S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14560S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14560S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L14560S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14560S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14560S7O0.localLedger at h
  simp at h
theorem linksP382L14570S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L14570S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L14570S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0028
