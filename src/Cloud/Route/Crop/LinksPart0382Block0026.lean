import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0026
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0026
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,13450,4,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433537693280850),(10878787173485113,16318180760227669),(12916323731298582,16875216946906290),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13450,5,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433537693280850),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13472,0,0),[(0,2358079250676146),(113187804032455044,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11250362245204854),(5439393586742556,10878787173485113),(8610882487532388,14858440902511088),(8159090380113834,8839014578456653),(4305441243766194,6458161865649291)]),((382,13472,1,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(5439393586742556,10878787173485113),(8610882487532388,16584011312696752),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,2,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,3,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11087741946404118),(16318180760227669,21757574346970226),(8610882487532388,16488072390842774),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,4,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,5,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11191488308572106),(16318180760227669,21757574346970226),(8610882487532388,16774419902062275),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,6,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(13598483966856391,16318180760227669),(1377649684860753,8610882487532388),(0,5439393586742556),(8610882487532388,15528038977412295),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,7,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,15914297225069144),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,9,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11294675503810359),(10878787173485113,16318180760227669),(8718821160521502,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13472,10,0),[(0,4716158501352293),(141484755040568805,155633230544625685),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,11179625466865642),(16318180760227669,20936596237362260),(10759961318612808,17221764975064777),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291)]),((382,13476,0,0),[(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11159707306721678),(5439393586742556,10878787173485113),(8610882487532388,14665715661497246),(8159090380113834,8839014578456653),(2152720621883097,4305441243766194)]),((382,13476,1,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(5439393586742556,10878787173485113),(8610882487532388,16378278955383123),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]),((382,13476,2,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L13450S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L13450S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L13472S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L13472S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L13472S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L13472S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L13472S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L13472S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L13472S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L13472S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L13472S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S8O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S8O0.localLedger at h
  simp at h
theorem linksP382L13472S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S9O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L13472S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13472S10O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13472S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L13476S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L13476S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L13476S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13476S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13476S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0026
