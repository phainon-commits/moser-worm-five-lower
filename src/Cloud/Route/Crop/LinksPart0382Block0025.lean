import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0025
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,12647,0,0),[(4716158501352293,7074237752028440),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14300836901991450),(5439393586742556,6119317785085375),(2152720621883097,3229080932824645)]),((382,12647,1,0),[(4716158501352293,7074237752028440),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(7534522176590839,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,14929442852796360),(5439393586742556,6799241983428195),(2152720621883097,3229080932824645)]),((382,12668,0,0),[(4716158501352293,5895198126690366),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(12916323731298582,14105915345511332),(5439393586742556,6119317785085375),(2152720621883097,2690900777353871)]),((382,12686,0,0),[(0,1179039625338073),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,11532224171195494),(0,2719696793371278),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291)]),((382,12686,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,11569112615311331),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]),((382,12686,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(2719696793371278,5439393586742556),(8610882487532388,11566684994968193),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]),((382,12755,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,11732148686429666),(5439393586742556,10878787173485113),(8912715175710639,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]),((382,12755,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(10763603109415485,11732148686429666),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291)]),((382,13446,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11373942460131782),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(6458161865649291,6996342021120065)]),((382,13446,1,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11374283292551581),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13446,2,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11377488414334388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13446,3,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,11080294794060298),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13450,0,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433521840610162),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(6458161865649291,6996342021120065)]),((382,13450,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433521840610162),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(6458161865649291,6996342021120065)]),((382,13450,2,0),[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433537693280850),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)]),((382,13450,3,0),[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(8610882487532388,11433537693280850),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L12647S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12647S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12647S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L12647S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12647S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12647S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L12668S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12668S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12668S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L12686S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12686S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12686S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L12686S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12686S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12686S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L12686S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12686S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12686S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L12755S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12755S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12755S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L12755S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L12755S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L12755S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L13446S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13446S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13446S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L13446S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13446S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13446S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L13446S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13446S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13446S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L13446S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13446S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13446S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP382L13450S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP382L13450S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP382L13450S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S2O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP382L13450S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L13450S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L13450S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0025
