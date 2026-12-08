import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0027
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,13476,3,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11075154925877573),(16318180760227669,21757574346970226),(8610882487532388,16500049083547818),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,4,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,5,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11123091240311305),(16318180760227669,21757574346970226),(8610882487532388,16768135759286227),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,6,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(1709282511629330,8610882487532388),(0,5439393586742556),(8610882487532388,15379081519017090),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,7,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,15828210738047972),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,9,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,10,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11116696128840439),(16318180760227669,21110321331980182),(10376204910620956,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13513,0,0),[(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11406879986366518),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,8839014578456653),(2152720621883097,4305441243766194)]),((382,13513,1,0),[(0,1179039625338073),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11419414404849416),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,8839014578456653),(2152720621883097,4305441243766194)]),((382,13513,2,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11520041393771502),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]),((382,13513,3,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11520442033994353),(10878787173485113,16318180760227669),(12916323731298582,16758763228029714),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]),((382,13513,4,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11520442033994353),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]),((382,13513,5,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11483759674597465),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194)]),((382,13571,0,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(8610882487532388,11001717428913819),(10878787173485113,16318180760227669),(8610882487532388,16025069923231770),(8159090380113834,9518938776799473),(4305441243766194,5381801554707742)]),((382,13571,1,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(8610882487532388,11185506807691017),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L13476S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L13476S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L13476S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L13476S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L13476S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L13476S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S8O0.localLedger at h
  simp at h
theorem linksP382L13476S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L13476S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L13513S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L13513S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L13513S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L13513S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L13513S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L13513S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13513S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13513S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L13571S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L13571S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13571S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13571S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0027
