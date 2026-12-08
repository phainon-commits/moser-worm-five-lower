import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0006
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,2096,3,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6049976492126700,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2096,4,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6049978653854521,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2113,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8072702332061613),(10878787173485113,13598483966856391),(5618329886561300,8610882487532388),(0,1359848396685639),(-269090077735388,0)]),((380,2113,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5036129026316815,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2113,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5373071056614107,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2113,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5553590461773864,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2113,4,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5036063453906241,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2113,5,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5178060869293322,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2304,1,0),[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(0,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(3814252727671314,8610882487532388),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L2096S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L2096S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L2113S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L2113S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L2113S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L2113S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L2113S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L2113S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2113S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2113S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L2304S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2304S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2304S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0006
