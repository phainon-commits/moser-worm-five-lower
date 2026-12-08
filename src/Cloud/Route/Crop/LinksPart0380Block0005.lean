import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0380Block0005
import Cloud.Route.Crop.Target0380
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0380Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((380,2080,4,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(5324952436467459,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,5,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(5324953877619340,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,6,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(5465791165742411,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,7,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5275127492493994,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,8,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5275129654221815,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2080,9,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5249879952694985,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2084,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8072702332061613),(2719696793371278,5439393586742556),(5323801676690674,8610882487532388),(1359848396685639,2719696793371278),(-269090077735388,0)]),((380,2084,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(5323803838418495,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2084,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(5491930778555609,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2084,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5180545415135750,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2084,4,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5180547576863571,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2084,5,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5250091802021456,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2090,0,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(5275302592447506,8610882487532388),(0,1359848396685639),(-269090077735388,0)]),((380,2090,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(5275100831184200,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]),((380,2096,1,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(5579256656194234,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]),((380,2096,2,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(5579258817922055,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0380.rows batchQueries = true := by native_decide
theorem linksP380L2080S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP380L2080S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP380L2080S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S6O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP380L2080S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S7O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP380L2080S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S8O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP380L2080S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2080S9O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2080S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP380L2084S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP380L2084S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP380L2084S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP380L2084S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP380L2084S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S4O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP380L2084S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2084S5O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2084S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP380L2090S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2090S0O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2090S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP380L2090S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2090S3O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2090S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP380L2096S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S1O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP380L2096S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P380L2096S2O0.localLedger k = some b → Target0380.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P380L2096S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0380Block0005
