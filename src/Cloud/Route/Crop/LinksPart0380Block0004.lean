import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0004
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,1193,1,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6268088344096045),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,4759469388399736),(-538180155470775,0)]),((380,1304,1,0),[(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(4502215400989027,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]),((380,1304,2,0),[(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(7161949827769614,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,1349,0,0),[(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(4607869848247139,6458161865649291),(1359848396685639,2719696793371278),(-134545038867694,0)]),((380,1349,1,0),[(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(5047150955900857,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]),((380,1383,0,0),[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(4305441243766194,6168886654384030),(10878787173485113,13598483966856391),(4374000441613580,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]),((380,1661,6,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4359589643381935,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]),((380,1666,0,0),[(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(5595129503008909,8610882487532388),(0,5439393586742556),(-538180155470775,0)]),((380,1666,1,0),[(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5758759328702116,8610882487532388),(0,5439393586742556),(-538180155470775,0)]),((380,2040,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(4710404201683408,8610882487532388),(0,1359848396685639),(-269090077735388,0)]),((380,2040,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(0,3537118876014220),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(4789237371288723,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2040,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,3537118876014220),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(4492891868896459,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8072702332061613),(0,2719696793371278),(5432010565657430,8610882487532388),(0,1359848396685639),(-269090077735388,0)]),((380,2080,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(5324952436467459,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(5465791165742411,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,3,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(5465791165742411,8610882487532388),(0,1359848396685639),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L1193S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1193S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1193S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L1304S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1304S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1304S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L1304S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1304S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1304S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L1349S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1349S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1349S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L1349S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1349S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1349S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L1383S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1383S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1383S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L1661S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1661S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1661S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L1666S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1666S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1666S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L1666S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L1666S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L1666S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L2040S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2040S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2040S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L2040S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2040S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2040S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L2040S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2040S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2040S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L2080S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L2080S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP380L2080S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP380L2080S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0004
